/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.Burke
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Moments aux -/

@[expose] public section

/-!
# Scalar coordinates for the one-level specialization

Z: `eq:H`, `eq:Z`, and `eq:Q`. The one-coordinate measurable equivalence
transports the approved scalar model without changing its normalization.
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- At one jump the Hamiltonian is the scalar Hamiltonian; Z, `eq:H`. -/
theorem H_one {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) (γ : JumpTimes 1) :
    H (fun i => StationaryOneLevel.originalPath M i) x 0 γ =
      StationaryOneLevel.hamiltonian M.val x 0 (γ 0) := by
  simp only [H, Fin.val_zero, Nat.sub_zero, Fin.sum_univ_one,
    Fin.castSucc_zero, jump_zero, jump_succ, zero_add,
    StationaryOneLevel.hamiltonian, ↓reduceIte, StationaryOneLevel.originalPath,
    ContinuousMap.coe_mk, add_zero]
  rfl

/-- Scale zero removes the mollifier, tilt, and cutoff; Z, `eq:Z`. -/
theorem weight_one {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) (γ : JumpTimes 1) :
    weight β (fun i => StationaryOneLevel.originalPath M i) x 0 γ =
      StationaryOneLevel.weight β (StationaryOneLevel.environment M 0) x 0
        StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β) (γ 0) := by
  have henv : StationaryOneLevel.environment M 0 = M.val := dite_eq_left rfl
  simp only [weight, H_one, StationaryOneLevel.weight,
    henv,
    StationaryOneLevel.zeroTilt, zero_mul, zero_add,
    StationaryOneLevel.fullCutoff, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]

/-- The scalar model supplies the all-level integral domain at n = 1;
Z, `eq:Z`, `eq:top`. -/
theorem integral_domain_one {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) :
    integral_domain β (fun i => StationaryOneLevel.originalPath M i) := by
  intro x k
  fin_cases k
  · let e : ℝ ≃ᵐ JumpTimes 1 := (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm
    have hr : reference β 1 = (StationaryOneLevel.reference β 0).map e := by
      simp only [reference, one_ne_zero, ↓reduceIte]
      rfl
    have hi := (StationaryOneLevel.partition_pos_provider M 0 x 0
      StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).1
    have hp := (StationaryOneLevel.partition_pos_provider M 0 x 0
      StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β)).2
    have he (γ : ℝ) : weight β (fun i => StationaryOneLevel.originalPath M i) x 0 (e γ) =
        StationaryOneLevel.weight β (StationaryOneLevel.environment M 0) x 0
          StationaryOneLevel.fullCutoff (StationaryOneLevel.zeroTilt β) γ := weight_one M x (e γ)
    change Integrable (weight β (fun i => StationaryOneLevel.originalPath M i) x 0) (reference β 1)
      ∧
      0 < normalization β 1 * ∫ γ, weight β (fun i => StationaryOneLevel.originalPath M i) x 0 γ
        ∂reference β 1
    rw [hr, e.measurableEmbedding.integrable_map_iff, e.measurableEmbedding.integral_map]
    exact ⟨by simpa only [Function.comp_def, he] using hi,
      by simpa only [StationaryOneLevel.partition, StationaryOneLevel.normalization,
        Fin.val_zero, Nat.sub_zero, normalization, he] using hp⟩
  · change Integrable _ (reference β 0) ∧ 0 < normalization β 0 * ∫ γ, _ ∂reference β 0
    simp only [reference, ↓reduceIte]
    refine ⟨integrable_dirac (by simp), ?_⟩
    simp only [normalization, pow_zero, inv_one, integral_dirac, one_mul,
      weight, Real.exp_pos]

/-- The bottom partition function agrees under scalar-to-tail transport;
Z, `eq:Z`. -/
theorem Z_one_zero {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) :
    Z ⟨(fun i => StationaryOneLevel.originalPath M i), integral_domain_one M⟩ x 0 =
      StationaryOneLevel.Z M 0 x 0 := by
  let e : ℝ ≃ᵐ JumpTimes 1 := (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm
  change normalization β 1 * ∫ γ, _ ∂((StationaryOneLevel.reference β 0).map e) = _
  rw [e.measurableEmbedding.integral_map]
  simp only [weight_one, StationaryOneLevel.Z, StationaryOneLevel.partition,
    normalization, StationaryOneLevel.normalization, Fin.val_zero, Nat.sub_zero]
  rfl

/-- All one-level partition functions agree, including the terminal point
mass; Z, `eq:Z`, `eq:top`. -/
theorem Z_one {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) (k : Fin 2) :
    Z ⟨(fun i => StationaryOneLevel.originalPath M i), integral_domain_one M⟩ x k =
      StationaryOneLevel.Z M 0 x k := by
  fin_cases k
  · exact Z_one_zero M x
  · change Z _ x (Fin.last 1) = StationaryOneLevel.Z M 0 x 1
    have henv : StationaryOneLevel.environment M 0 = M.val := dite_eq_left rfl
    exact (terminal_level_provider _ x).1.trans
      (by rw [(StationaryOneLevel.terminal_level_provider M 0 x).1, henv]; rfl)

/-- The scalar Gibbs law transports to the one-coordinate law; Z, `eq:Q`. -/
theorem Q_one_zero {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (x : ℝ) :
    Q ⟨(fun i => StationaryOneLevel.originalPath M i), integral_domain_one M⟩ x 0 =
      (StationaryOneLevel.Q M 0 x 0).map (fun γ _ => γ) := by
  let e : ℝ ≃ᵐ JumpTimes 1 := (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm
  have henv : StationaryOneLevel.environment M 0 = M.val := dite_eq_left rfl
  have hdm : Measurable (fun γ => ENNReal.ofReal
      (StationaryOneLevel.density M 0 x 0 StationaryOneLevel.fullCutoff
        (StationaryOneLevel.zeroTilt β) γ)) := by
    simp only [StationaryOneLevel.density, StationaryOneLevel.weight,
      henv,
      StationaryOneLevel.zeroTilt, zero_mul, zero_add,
      StationaryOneLevel.fullCutoff, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one,
      StationaryOneLevel.hamiltonian]
    have h0 := (M.property.1 0).measurable
    have h1 := (M.property.1 1).measurable
    fun_prop
  change _ = (StationaryOneLevel.Q M 0 x 0).map e
  rw [StationaryOneLevel.Q, StationaryOneLevel.truncatedQ,
    PathLaws.map_withDensity_equiv _ e _ hdm]
  change (reference β 1).withDensity _ =
    ((StationaryOneLevel.reference β 0).map e).withDensity _
  congr 1
  funext γ
  simp only [StationaryOneLevel.density, Z_one_zero, weight_one,
    normalization, StationaryOneLevel.normalization, Fin.val_zero, Nat.sub_zero]
  rfl

/-- Sublinear growth leaves exponential terminal decay after every fixed
nonnegative Hamiltonian insertion and every tilt below beta;
R, `H_grow`, `int_uc`. This is a pathwise estimate at all levels. -/
theorem integrable_exp_tilted_H_of_polynomial (β : PositiveReal) {n : ℕ}
    (B : Environment n) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ)))
    (x : ℝ) (k : Fin (n + 1)) (q lam : ℝ) (hq : 0 ≤ q) (hlam : lam < β.val) :
    Integrable (fun γ => Real.exp (lam * jump γ (Fin.last (n - k.val)) + q * H B x k γ))
      (reference β (n - k.val)) := by
  have hβ := β.property
  by_cases h0 : n - k.val = 0
  · simp only [reference, h0, ↓reduceIte]
    exact integrable_dirac (by simp)
  have hm := Nat.pos_of_ne_zero h0
  let δ := (β.val - lam) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlam)
  let ε := δ / (q + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hqe : q * ε ≤ δ := by
    have he : (q + 1) * ε = δ := mul_div_cancel₀ δ (by positivity)
    nlinarith only [he, hε]
  obtain ⟨C, _, hH⟩ := H_linear_bound B x k M hM hb ε hε
  rw [reference_density_provider β _ hm]
  have hd : Measurable (fun γ : JumpTimes (n - k.val) =>
      ENNReal.ofReal (β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val)))))
        := by
    unfold jump
    split <;> fun_prop
  rw [integrable_withDensity_iff_integrable_smul' hd (by simp)]
  have hdn (γ : JumpTimes (n - k.val)) :
      0 ≤ β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val))) := by positivity
  simp only [ENNReal.toReal_ofReal (hdn _), smul_eq_mul]
  have hc : Continuous (fun γ : JumpTimes (n - k.val) =>
      β.val ^ (n - k.val) * Real.exp (-β.val * jump γ (Fin.last (n - k.val))) *
        Real.exp (lam * jump γ (Fin.last (n - k.val)) + q * H B x k γ)) := by
    have hh := continuous_H B x k
    unfold jump
    split <;> fun_prop
  apply ((integrableOn_simplex_exp _ hm δ hδ).const_mul
    (β.val ^ (n - k.val) * Real.exp (q * C))).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_simplex _).measurableSet] with γ hγ
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg β.property.le _)
  apply Real.exp_le_exp.mpr
  have hT := (jump_bounds hγ.monotone (Fin.last (n - k.val))).1
  have hbound := mul_le_mul_of_nonneg_left (hH γ hγ.monotone) hq
  have hdecay := mul_le_mul_of_nonneg_right hqe hT
  dsimp only [δ] at hdecay ⊢
  nlinarith only [hbound, hdecay]

/-- The normalized Gibbs density is integrable and has total mass one at
every start and level; Z, `eq:Q`. -/
theorem Q_probability {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) :
    Integrable (fun γ => normalization β (n - k.val) * weight β M.val x k γ / Z M x k)
      (reference β (n - k.val)) ∧ IsProbabilityMeasure (Q M x k) := by
  have hz : 0 < Z M x k := (M.property x k).2
  have hi := ((M.property x k).1.const_mul (normalization β (n - k.val))).div_const (Z M x k)
  have hn (γ : JumpTimes (n - k.val)) :
      0 ≤ normalization β (n - k.val) * weight β M.val x k γ / Z M x k :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (Real.exp_nonneg _)) hz.le
  have hmass : (∫ γ, normalization β (n - k.val) * weight β M.val x k γ / Z M x k
      ∂reference β (n - k.val)) = 1 := by
    rw [integral_div, integral_const_mul]
    exact div_self hz.ne'
  refine ⟨hi, ⟨?_⟩⟩
  change ((reference β (n - k.val)).withDensity _ univ) = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    hmass, ENNReal.ofReal_one]

/-- Integrability against the quenched law is integrability of the inserted
unnormalized Gibbs weight; Z, `eq:Q`, R, `int_uc`. -/
theorem integrable_Q_iff {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ) :
    Integrable g (Q M x k) ↔
      Integrable (fun γ => weight β M.val x k γ * g γ) (reference β (n - k.val)) := by
  have hz : Z M x k ≠ 0 := (M.property x k).2.ne'
  have hn (γ : JumpTimes (n - k.val)) :
      0 ≤ normalization β (n - k.val) * weight β M.val x k γ / Z M x k := by
    exact div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (Real.exp_nonneg _)) (M.property x k).2.le
  unfold Q
  rw [integrable_withDensity_iff_integrable_smul₀'
    (Q_probability M x k).1.aemeasurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  have he (γ : JumpTimes (n - k.val)) :
      normalization β (n - k.val) * weight β M.val x k γ / Z M x k * g γ =
        (normalization β (n - k.val) / Z M x k) * (weight β M.val x k γ * g γ) := by ring
  simp only [he]
  exact integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (div_ne_zero (inv_ne_zero (pow_ne_zero _ β.property.ne')) hz)) _

/-- Every quenched integral equals its normalized inserted Gibbs integral;
Z, `eq:Q`. Integrability is retained in the conclusion. -/
theorem integral_Q {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hg : Integrable g (Q M x k)) :
    Integrable (fun γ => weight β M.val x k γ * g γ) (reference β (n - k.val)) ∧
      (∫ γ, g γ ∂Q M x k) = normalization β (n - k.val) *
        (∫ γ, weight β M.val x k γ * g γ ∂reference β (n - k.val)) / Z M x k := by
  refine ⟨(integrable_Q_iff M x k g).mp hg, ?_⟩
  have hn (γ : JumpTimes (n - k.val)) :
      0 ≤ normalization β (n - k.val) * weight β M.val x k γ / Z M x k :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (Real.exp_nonneg _)) (M.property x k).2.le
  unfold Q
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (Q_probability M x k).1.aemeasurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul,
    div_mul_eq_mul_div, mul_assoc, integral_div, integral_const_mul]

/-- Every jump under the reference law lies in the closed simplex,
including the zero-jump point mass; Z, `eq:shifted-reference`, `eq:top`. -/
theorem reference_ae_closedSimplex (β : PositiveReal) (m : ℕ) :
    ∀ᵐ γ ∂reference β m, γ ∈ closedSimplex m := by
  by_cases hm : m = 0
  · subst m
    simp only [reference, ↓reduceIte, ae_dirac_eq]
    intro i j _
    simp only [jump, dite_eq_ite, ite_self]
    exact le_rfl
  · rw [reference_density_provider β m (Nat.pos_of_ne_zero hm)]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (isOpen_simplex m).measurableSet] with γ hγ
    exact hγ.monotone

/-- A single integrable majorant controls every fixed Hamiltonian insertion
on a bounded spatial window and a common polynomial envelope;
R, `int_uc`. This is a pathwise bound, including the terminal point mass. -/
theorem uniform_integrable_exp_H_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (M K q : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    ∃ g : JumpTimes (n - k.val) → ℝ,
      Integrable g (reference β (n - k.val)) ∧
        ∀ B : Environment n, (∀ i t, |B i t| ≤ M * (1 + |t| ^ (3 / 4 : ℝ))) →
          ∀ x : ℝ, |x| ≤ K → ∀ γ : JumpTimes (n - k.val),
            γ ∈ closedSimplex (n - k.val) → Real.exp (q * H B x k γ) ≤ g γ := by
  let ε := β.val / (2 * (q + 1))
  have hε : 0 < ε := div_pos β.property (by positivity)
  obtain ⟨C, _, hC⟩ := uniform_H_linear_bound k M K ε hM hK hε
  let g := fun γ : JumpTimes (n - k.val) =>
    Real.exp (q * C) * Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val)))
  have hi : Integrable (fun γ : JumpTimes (n - k.val) =>
      Real.exp (β.val / 2 * jump γ (Fin.last (n - k.val)))) (reference β (n - k.val)) := by
    let B : Environment n := fun _ => 0
    have hb (i : Fin (n + 1)) (t : ℝ) : |B i t| ≤ 0 * (1 + |t| ^ (3 / 4 : ℝ)) := by simp only [B,
      ContinuousMap.zero_apply, abs_zero, zero_mul, le_refl]
    have hh := integrable_exp_tilted_H_of_polynomial β B 0 le_rfl hb 0 k 0 (β.val / 2) le_rfl
      (by linarith only [β.property])
    simpa only [zero_mul, add_zero] using hh
  refine ⟨g, hi.const_mul _, fun B hb x hx γ hγ => ?_⟩
  dsimp only [g]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left (hC B hb x hx γ hγ) hq
  have hT := (jump_bounds hγ (Fin.last (n - k.val))).1
  have hqe : q * ε ≤ β.val / 2 := by
    have he : (2 * (q + 1)) * ε = β.val := mul_div_cancel₀ β.val (by positivity)
    nlinarith only [he, hε]
  have ht := mul_le_mul_of_nonneg_right hqe hT
  linarith only [hh, ht]

/-- Continuity in the spatial start follows from the continuous environment
at each fixed tail; R, `D_Hloc`, Z, `eq:H`. -/
theorem continuous_H_start {n : ℕ} (B : Environment n) (k : Fin (n + 1))
    (γ : JumpTimes (n - k.val)) : Continuous (fun x => H B x k γ) := by
  unfold H
  exact ((B _).continuous.comp (continuous_id.add continuous_const)).add
    (continuous_finsetSum _ fun j _ =>
      ((B _).continuous.comp (continuous_id.add continuous_const)).sub
        ((B _).continuous.comp (continuous_id.add continuous_const)))

/-- The finite-jump reference is finite, including its terminal point mass;
Z, `eq:reference`. -/
instance referenceIsFiniteMeasure (β : PositiveReal) (m : ℕ) : IsFiniteMeasure (reference β m) := by
  let B : Environment m := fun _ => 0
  have hb (i : Fin (m + 1)) (t : ℝ) : |B i t| ≤ 0 * (1 + |t| ^ (3 / 4 : ℝ)) := by simp [B]
  have hi := integrable_exp_tilted_H_of_polynomial β B 0 le_rfl hb 0 ⟨0, Nat.zero_lt_succ m⟩ 0 0
    le_rfl β.property
  have hi' : Integrable (fun _ : JumpTimes m => (1 : ℝ)) (reference β m) := by
    simpa only [Nat.sub_zero, zero_mul, zero_add, Real.exp_zero] using hi
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi'

/-- The reference assigns positive mass to tails ending before one;
R, the deterministic set U_0 in `LP_logZRL`. -/
theorem reference_subunit_pos (β : PositiveReal) (m : ℕ) :
    0 < (reference β m) {γ | jump γ (Fin.last m) < 1} := by
  by_cases hm : m = 0
  · subst m
    simp [reference, jump]
  have hm' := Nat.pos_of_ne_zero hm
  rw [reference_density_provider β m hm']
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hd : Measurable (fun γ : JumpTimes m => ENNReal.ofReal
      (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m)))) := by unfold jump; split <;> fun_prop
  have heq := (withDensity_apply_eq_zero hd).mp hzero
  have hsupport : {γ : JumpTimes m | ENNReal.ofReal
      (β.val ^ m * Real.exp (-β.val * jump γ (Fin.last m))) ≠ 0} = univ := by
    ext γ
    simp only [mem_ofPred_eq, mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (mul_pos (pow_pos β.property _) (Real.exp_pos _))
  have htime : Measurable (fun γ : JumpTimes m => jump γ (Fin.last m)) := by
    unfold jump
    split <;> fun_prop
  rw [hsupport, univ_inter, Measure.restrict_apply (measurableSet_lt htime measurable_const)] at heq
  apply (ne_of_gt ?_) heq
  have ho : IsOpen ({γ : JumpTimes m | jump γ (Fin.last m) < 1} ∩ simplex m) :=
    (isOpen_lt (by unfold jump; split <;> fun_prop) continuous_const).inter (isOpen_simplex m)
  apply ho.measure_pos volume
  let γ : JumpTimes m := fun i => (i.val + 1 : ℝ) / (m + 1)
  have hj (j : Fin (m + 1)) : jump γ j = (j.val : ℝ) / (m + 1) := by
    unfold jump
    split
    · next h => simp only [h, Nat.cast_zero, zero_div]
    · next h => dsimp only [γ]; push_cast [Nat.cast_sub (show 1 ≤ j.val by omega)]; ring
  refine ⟨γ, ?_, ?_⟩
  · rw [mem_ofPred_eq, hj]
    have hmp : (0 : ℝ) < m + 1 := by positivity
    rw [div_lt_one hmp, Fin.val_last]
    linarith
  · intro i j hij
    rw [hj, hj]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

/-- The Hamiltonian grows at most polynomially in the terminal jump,
uniformly on bounded starts; R, `H_grow`. -/
theorem H_polynomial_bound {n : ℕ} (k : Fin (n + 1)) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Environment n) (A : ℝ), 0 ≤ A →
      (∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x, |x| ≤ K → ∀ γ ∈ closedSimplex (n - k.val),
        |H B x k γ| ≤ C * A * (1 + jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ)) := by
  let d : ℝ := 2 * (n - k.val : ℕ) + 1
  refine ⟨d * (1 + K ^ (3 / 4 : ℝ)), by dsimp only [d]; positivity, fun B A hA hb x hx γ hγ => ?_⟩
  let T := jump γ (Fin.last (n - k.val))
  have hT : 0 ≤ T := (jump_bounds hγ _).1
  let D := A * (1 + K ^ (3 / 4 : ℝ)) * (1 + T ^ (3 / 4 : ℝ))
  have he (i : Fin (n + 1)) (j : Fin (n - k.val + 1)) : |B i (x + jump γ j)| ≤ D := by
    have hj := jump_bounds hγ j
    have hpow : |x + jump γ j| ^ (3 / 4 : ℝ) ≤ K ^ (3 / 4 : ℝ) + T ^ (3 / 4 : ℝ) := by
      apply (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans ?_) (by norm_num)).trans
        (Real.rpow_add_le_add_rpow hK hT (by norm_num) (by norm_num))
      rw [abs_of_nonneg hj.1]
      exact add_le_add hx hj.2
    have hp := mul_nonneg (Real.rpow_nonneg hK (3 / 4 : ℝ)) (Real.rpow_nonneg hT (3 / 4 : ℝ))
    have hh := mul_le_mul_of_nonneg_left hpow hA
    have hprod := mul_nonneg hA hp
    have hb' := hb i (x + jump γ j)
    dsimp only [D]
    nlinarith only [hh, hprod, hb']
  have hsum : |∑ j : Fin (n - k.val),
      (B ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) -
        B ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc))| ≤ (n - k.val : ℕ) * (2 * D) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : Fin (n - k.val), 2 * D := Finset.sum_le_sum fun j _ =>
        ((abs_sub _ _).trans (add_le_add (he _ _) (he _ _))).trans_eq (by ring)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh := (abs_add_le _ _).trans (add_le_add (he (Fin.last n) (Fin.last (n - k.val))) hsum)
  change |H B x k γ| ≤ _
  exact hh.trans_eq (by dsimp only [D, d]; ring)

/-- Jensen on a positive-mass restriction gives the lower partition bound;
R, `LP_logZRL`. The bounded-section premise is ordinary integrability. -/
theorem exp_integral_lower_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (U : Set E)
    (hpos : 0 < μ U) (f : E → ℝ) (hf : IntegrableOn f U μ)
    (he : Integrable (fun t => Real.exp (f t)) μ) (L : ℝ)
    (hL : ∀ᵐ t ∂μ.restrict U, -L ≤ f t) :
    μ.real U * Real.exp (-L) ≤ ∫ t, Real.exp (f t) ∂μ := by
  have hu : 0 < μ.real U := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ U)
  have hav : -L ≤ ⨍ t in U, f t ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    have hh := integral_mono_ae (integrable_const (-L)) hf hL
    rw [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, smul_eq_mul] at hh
    exact (le_inv_mul_iff₀ hu).2 hh
  have hj := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
    isClosed_univ hpos.ne' (measure_ne_top μ U) (Filter.Eventually.of_forall fun _ => mem_univ _)
      hf he.integrableOn
  have hh := (Real.exp_le_exp.mpr hav).trans hj
  rw [setAverage_eq, smul_eq_mul] at hh
  have hmul := mul_le_mul_of_nonneg_left hh hu.le
  rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul] at hmul
  exact hmul.trans
    (setIntegral_le_integral he (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))

/-- The Hamiltonian is jointly continuous in the environment, starting
point, and finitely many jumps; Z, `eq:H`. -/
theorem continuous_H_joint {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun z : (Environment n × ℝ) × JumpTimes (n - k.val) => H z.1.1 z.1.2 k z.2) := by
  have hj (j : Fin (n - k.val + 1)) :
      Continuous (fun z : (Environment n × ℝ) × JumpTimes (n - k.val) => jump z.2 j) := by
    unfold jump
    split <;> fun_prop
  unfold H
  apply Continuous.add
  · exact ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).eval
      ((continuous_snd.comp continuous_fst).add (hj _))
  · apply continuous_finsetSum
    intro j _
    exact (((continuous_apply _).comp (continuous_fst.comp continuous_fst)).eval
      ((continuous_snd.comp continuous_fst).add (hj _))).sub
        (((continuous_apply _).comp (continuous_fst.comp continuous_fst)).eval
          ((continuous_snd.comp continuous_fst).add (hj _)))

/-- The guarded partition and free energy are jointly measurable in their
actual model and starting point; Z, `eq:Z`, R, `LP_logZRL`. -/
theorem measurable_Z_F {β : PositiveReal} {n : ℕ} (k : Fin (n + 1)) :
    Measurable (fun z : Model β n × ℝ => Z z.1 z.2 k) ∧
      Measurable (fun z : Model β n × ℝ => F z.1 z.2 k) := by
  have hc := (continuous_H_joint k).comp
    (show Continuous (fun z : (Model β n × ℝ) × JumpTimes (n - k.val) =>
      ((z.1.1.val, z.1.2), z.2)) by fun_prop)
  have hw := (Real.continuous_exp.comp (hc.const_mul β.val)).stronglyMeasurable
  have hz : Measurable (fun z : Model β n × ℝ => Z z.1 z.2 k) :=
    (hw.integral_prod_right' (ν := reference β (n - k.val))).measurable.const_mul _
  exact ⟨hz, hz.log.const_mul _⟩

/-- The exponential Hamiltonian as a continuous function of starts in K;
R, `int_uc`. Its norm records the compact-uniform error. -/
noncomputable def expHOn {n : ℕ} (K : Compacts ℝ) (q : ℝ) (B : Environment n)
    (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) : C(K, ℝ) :=
  ⟨fun x => Real.exp (q * H B x.val k γ), Real.continuous_exp.comp
    (((continuous_H_start B k γ).comp continuous_subtype_val).const_mul q)⟩

/-- The compact exponential profile is jointly continuous in the
environment and tail; R, `D_Hloc`, `int_uc`. -/
theorem continuous_expHOn {n : ℕ} (K : Compacts ℝ) (q : ℝ) (k : Fin (n + 1)) :
    Continuous (fun z : Environment n × JumpTimes (n - k.val) => expHOn K q z.1 k z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hh := (continuous_H_joint k).comp
    (show Continuous (fun z : (Environment n × JumpTimes (n - k.val)) × K =>
      ((z.1.1, z.2.val), z.1.2)) by fun_prop)
  exact Real.continuous_exp.comp (hh.const_mul q)

/-- A logarithmic exponential-moment bound gives polynomial ordinary
moments without exponentiating its random constant; R, `expec_Q`. -/
theorem moment_le_of_exponential_moment {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (T : E → ℝ) (p : ℕ)
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) (hT : ∀ᵐ t ∂μ, 0 ≤ T t)
    (hp : Integrable (fun t => T t ^ p) μ) (he : Integrable (fun t => Real.exp (δ * T t)) μ)
    (hmgf : (∫ t, Real.exp (δ * T t) ∂μ) ≤ Real.exp L) :
    (∫ t, T t ^ p ∂μ) ≤ (2 * L / δ) ^ p + (p.factorial : ℝ) / (δ / 2) ^ p := by
  let C := (p.factorial : ℝ) / (δ / 2) ^ p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hi : Integrable (fun t => Real.exp (δ * T t - L)) μ := by
    simpa only [Real.exp_sub, div_eq_mul_inv, Real.exp_neg] using he.mul_const (Real.exp (-L))
  have hmass : (∫ t, Real.exp (δ * T t - L) ∂μ) ≤ 1 := by
    simp only [Real.exp_sub, integral_div]
    exact (div_le_one (Real.exp_pos L)).2 hmgf
  have hpoint : ∀ᵐ t ∂μ, T t ^ p ≤ (2 * L / δ) ^ p + C * Real.exp (δ * T t - L) := by
    filter_upwards [hT] with t ht
    by_cases hsmall : T t ≤ 2 * L / δ
    · exact (pow_le_pow_left₀ ht hsmall p).trans (le_add_of_nonneg_right (by positivity))
    · have hlarge : L ≤ δ * T t / 2 := by
        have hh := (div_lt_iff₀ hδ).mp (lt_of_not_ge hsmall)
        linarith only [hh]
      have hf : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
      have hh := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _
        (mul_nonneg (half_pos hδ).le ht) p)
      have hpow : T t ^ p ≤ C * Real.exp (δ / 2 * T t) := by
        calc
          _ = ((δ / 2) * T t) ^ p / (δ / 2) ^ p := by
            rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (half_pos hδ).ne')]
          _ ≤ (Real.exp (δ / 2 * T t) * p.factorial) / (δ / 2) ^ p :=
            div_le_div_of_nonneg_right hh (pow_nonneg (half_pos hδ).le p)
          _ = _ := by dsimp only [C]; ring
      have hexp : Real.exp (δ / 2 * T t) ≤ Real.exp (δ * T t - L) :=
        Real.exp_le_exp.mpr (by linarith only [hlarge])
      exact (hpow.trans (mul_le_mul_of_nonneg_left hexp hC)).trans
        (le_add_of_nonneg_left (pow_nonneg (div_nonneg (by positivity) hδ.le) p))
  have hh := integral_mono_ae hp ((integrable_const _).add (hi.const_mul C)) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (hi.const_mul C), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hh
  have hlast := mul_le_mul_of_nonneg_left hmass hC
  dsimp only [C] at hh hlast
  linarith only [hh, hlast]

/-- The short-tail set used in Jensen has a linear Hamiltonian envelope;
R, the lower-bound step in `LP_logZRL`. -/
theorem short_tail_H_bound (β : PositiveReal) {n : ℕ} (k : Fin (n + 1))
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Environment n) (A : ℝ), 0 ≤ A →
      (∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) → ∀ x, |x| ≤ K →
      ∀ᵐ γ ∂(reference β (n - k.val)).restrict {γ | jump γ (Fin.last (n - k.val)) < 1},
        |β.val * H B x k γ| ≤ C * A := by
  obtain ⟨C, hC, hh⟩ := H_polynomial_bound k K hK
  refine ⟨2 * β.val * C, mul_pos (mul_pos (by norm_num) β.property) hC, fun B A hA hb x hx => ?_⟩
  have hU : MeasurableSet {γ : JumpTimes (n - k.val) | jump γ (Fin.last (n - k.val)) < 1} := by
    unfold jump
    split <;> exact measurableSet_lt (by fun_prop) measurable_const
  filter_upwards [(reference_ae_closedSimplex β (n - k.val)).filter_mono (ae_mono
    Measure.restrict_le_self),
    ae_restrict_mem hU] with γ hγ hγU
  have hT := (jump_bounds hγ (Fin.last (n - k.val))).1
  have hp := Real.rpow_le_one hT hγU.le (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hH := mul_le_mul_of_nonneg_left (hh B A hA hb x hx γ hγ) β.property.le
  rw [abs_mul, abs_of_pos β.property]
  nlinarith only [hH, mul_nonneg (mul_nonneg (mul_nonneg β.property.le hC.le) hA) (sub_nonneg.mpr
    hp)]

/-- Natural moments control every smaller nonnegative real moment on a
finite measure space; R, the finite-moment assertions in `LP_logZRL`, `expec_Q`. -/
theorem integrable_rpow_of_integrable_pow {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (hf : AEStronglyMeasurable f μ)
    (p : ℕ) (q : ℝ) (hq : 0 ≤ q) (hqp : q ≤ p)
    (hi : Integrable (fun a => |f a| ^ p) μ) :
    Integrable (fun a => |f a| ^ q) μ ∧
      (∫ a, |f a| ^ q ∂μ) ≤ μ.real univ + ∫ a, |f a| ^ p ∂μ := by
  have hb (a : E) : |f a| ^ q ≤ 1 + |f a| ^ p := by
    by_cases ha : |f a| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) ha hq).trans
        (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) p))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha) hqp
      rw [Real.rpow_natCast] at hh
      exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hsum : Integrable (fun a => 1 + |f a| ^ p) μ := (integrable_const 1).add hi
  have hmeas : AEStronglyMeasurable (fun a => |f a| ^ q) μ :=
    (hf.norm.aemeasurable.pow_const q).aestronglyMeasurable
  have hj := hsum.mono' hmeas (Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hb a)
  refine ⟨hj, ?_⟩
  simpa only [integral_add (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one] using
    integral_mono hj hsum hb

end PathLaws.StationaryOCY
