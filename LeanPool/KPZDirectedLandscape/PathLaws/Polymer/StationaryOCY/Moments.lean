/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.MomentsAux

/-! # Moments -/

@[expose] public section

/-!
# Moments and truncation for the stationary O'Connell–Yor polymer

Z: `eq:Z`, `eq:Q`, `eq:vertical`, `eq:top-process`, `eq:bottom-process`.
The providers preserve the exact panel-approved specialization statements.
R: `H_grow`, `int_uc`, and `expec_Q` give the pathwise insertion estimates.
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

namespace PathLaws.StationaryOCY

/-- At n = 1, the all-level Z,F,Q,V,G are the already approved one-level
objects at scale zero; Z, `eq:Z`, `eq:Q`, `eq:vertical`.
Only the jump-coordinate carrier changes, by the explicit scalar-to-tail map.
The domain witness is produced in the conclusion, not required as a premise. -/
theorem one_level_identification_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) :
    ∃ h : integral_domain β (fun i => StationaryOneLevel.originalPath M i),
      (∀ (u : ℝ) (k : Fin 2),
        Z ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k = StationaryOneLevel.Z M 0 u k ∧
        F ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k = StationaryOneLevel.F M 0 u k ∧
        Q ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u k =
          (StationaryOneLevel.Q M 0 u k).map (fun γ _ => γ)) ∧
      (∀ u, V ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u 0 = StationaryOneLevel.V M 0 u ∧
        G ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ u 0 = StationaryOneLevel.G M 0 u)
          := by
  refine ⟨integral_domain_one M, ?_, ?_⟩
  · intro u k
    refine ⟨Z_one M u k, ?_, ?_⟩
    · exact congrArg (fun z => β.val⁻¹ * Real.log z) (Z_one M u k)
    · fin_cases k
      · exact Q_one_zero M u
      · change Q _ u (Fin.last 1) = (StationaryOneLevel.Q M 0 u 1).map (fun γ _ => γ)
        rw [(terminal_level_provider _ u).2.2,
          (StationaryOneLevel.terminal_level_provider M 0 u).2.2,
          Measure.map_dirac' (by fun_prop)]
  · intro u
    constructor
    · unfold V StationaryOneLevel.V F StationaryOneLevel.F
      rw [Z_one M u, Z_one M u]
      rfl
    · exact congrArg₂ (fun a b : ℝ => a / b) (Z_one M u 1) (Z_one M u 0)

/-- The horizontal coordinates at n = 1 are exactly the approved bottom and
top processes, as functions on the whole nonnegative half-line;
Z, `eq:top-process`, `eq:bottom-process`. -/
theorem one_level_horizontal_identification_provider {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) (c : ℝ) :
    ∃ h : integral_domain β (fun i => StationaryOneLevel.originalPath M i),
      (fun s : ℝ≥0 => horizontal (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩
        (oneLevelPath c) 0 ⟨s, by simp [horizontalInterval]⟩) = StationaryOneLevel.bottomProcess M c
          ∧
      (fun s : ℝ≥0 => horizontal (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩
        (oneLevelPath c) 1 ⟨s, by simp [horizontalInterval]⟩) = StationaryOneLevel.topProcess M c
          := by
  obtain ⟨h, hid, _⟩ := one_level_identification_provider M
  refine ⟨h, ?_, ?_⟩
  · funext s
    change F (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ (c + s.val) 0 -
      F (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ c 0 = _
    exact congrArg₂ (fun a b : ℝ => a - b) (hid (c + s.val) 0).2.1 (hid c 0).2.1
  · funext s
    change F (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ c (Fin.last 1) -
      F (n := 1) ⟨(fun i => StationaryOneLevel.originalPath M i), h⟩ (c - s.val) (Fin.last 1) = _
    rw [(terminal_level_provider _ c).2.1,
      (terminal_level_provider _ (c - s.val)).2.1]
    rfl

/-- Every subcritical terminal exponential insertion is quenched integrable
under a polynomial environment; R, `H_grow`, `int_uc`, `expec_Q`. -/
theorem integrable_Q_exp_terminal_of_polynomial {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (x : ℝ) (k : Fin (n + 1)) (lam : ℝ) (hlam : lam < β.val) :
    Integrable (fun γ => Real.exp (lam * jump γ (Fin.last (n - k.val)))) (Q M x k) := by
  rw [integrable_Q_iff]
  have hi := integrable_exp_tilted_H_of_polynomial β M.val A hA hb x k β.val lam
    β.property.le hlam
  simpa only [weight, Real.exp_add, mul_comm] using hi

/-- The terminal jump has every natural moment under the quenched law;
R, `expec_Q`. The bound is pathwise and needs no partition-function moment. -/
theorem integrable_Q_terminal_pow_of_polynomial {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (x : ℝ) (k : Fin (n + 1)) (p : ℕ) :
    Integrable (fun γ => jump γ (Fin.last (n - k.val)) ^ p) (Q M x k) := by
  let δ := β.val / 2
  have hδ : 0 < δ := half_pos β.property
  have hi := integrable_Q_exp_terminal_of_polynomial M A hA hb x k δ (by
    dsimp only [δ]; linarith only [β.property])
  have hc : Continuous (fun γ : JumpTimes (n - k.val) => jump γ (Fin.last (n - k.val)) ^ p) := by
    unfold jump
    split <;> fun_prop
  apply (hi.const_mul ((p.factorial : ℝ) / δ ^ p)).mono' hc.aestronglyMeasurable
  have hs : ∀ᵐ γ ∂Q M x k, γ ∈ closedSimplex (n - k.val) :=
    (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β _)
  filter_upwards [hs] with γ hγ
  have hT := (jump_bounds hγ (Fin.last (n - k.val))).1
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT p)]
  have hf : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr p.factorial_pos
  have hh := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (mul_nonneg hδ.le hT) p)
  calc
    _ = (δ * jump γ (Fin.last (n - k.val))) ^ p / δ ^ p := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hδ.ne')]
    _ ≤ (Real.exp (δ * jump γ (Fin.last (n - k.val))) * p.factorial) / δ ^ p :=
      div_le_div_of_nonneg_right hh (pow_nonneg hδ.le p)
    _ = _ := by ring

/-- Brownian inputs have all quenched terminal moments on one common event
for every start and level; R, `B_poly`, `expec_Q`. -/
theorem ae_integrable_Q_terminal_pow {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P) :
    ∀ᵐ M ∂P, ∀ (x : ℝ) (k : Fin (n + 1)) (p : ℕ),
      Integrable (fun γ => jump γ (Fin.last (n - k.val)) ^ p) (Q M x k) := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  have hf := (polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB).1
  filter_upwards [hf] with M hfin
  obtain ⟨hA, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hfin
  exact fun x k p => integrable_Q_terminal_pow_of_polynomial M _ (zero_le_one.trans hA) hb x k p

/-- Terminal cutoffs exhaust every integrable Banach-valued insertion,
including the empty tail; R, `LPcvg_ZR`, `int_uc`. -/
theorem tendsto_integral_terminal_truncation {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure (JumpTimes m)) (g : JumpTimes m → E) (hg : Integrable g ν) :
    (∀ R : ℕ, IntegrableOn g {γ | jump γ (Fin.last m) ≤ (R : ℝ)} ν) ∧
      Filter.Tendsto (fun R : ℕ => ∫ γ in {γ | jump γ (Fin.last m) ≤ (R : ℝ)}, g γ ∂ν)
        Filter.atTop (𝓝 (∫ γ, g γ ∂ν)) := by
  -- The terminal coordinate is continuous, also when there are no jumps.
  have hc : Continuous (fun γ : JumpTimes m => jump γ (Fin.last m)) := by
    unfold jump
    split <;> fun_prop
  -- Natural cutoffs increase and cover the whole tail space.
  have hu : (⋃ R : ℕ, {γ : JumpTimes m | jump γ (Fin.last m) ≤ (R : ℝ)}) = univ := by
    ext γ
    simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_ge _
  have hm : Monotone (fun R : ℕ => {γ : JumpTimes m | jump γ (Fin.last m) ≤ (R : ℝ)}) := by
    intro R S hRS γ hγ
    change jump γ (Fin.last m) ≤ (R : ℝ) at hγ
    change jump γ (Fin.last m) ≤ (S : ℝ)
    exact hγ.trans (Nat.cast_le.mpr hRS)
  -- Integrability permits exhaustion for both scalar and compact-profile integrals.
  have ht := tendsto_setIntegral_of_monotone (fun R : ℕ => isClosed_le hc continuous_const
    |>.measurableSet)
    hm hg.integrableOn
  exact ⟨fun _ => hg.integrableOn, by simpa only [hu, Measure.restrict_univ] using ht⟩

/-- Removing the terminal cutoff recovers every integrable quenched
insertion; R, `int_uc`. -/
theorem tendsto_integral_Q_truncation {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) (g : JumpTimes (n - k.val) → ℝ)
    (hg : Integrable g (Q M x k)) :
    Filter.Tendsto (fun R : ℕ => ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)},
      g γ ∂Q M x k) Filter.atTop (𝓝 (∫ γ, g γ ∂Q M x k)) := by
  exact (tendsto_integral_terminal_truncation (Q M x k) g hg).2

/-- Every natural power of the Gibbs density is reference-integrable under
a polynomial environment; R, `int_uc`. These are quenched bounds. -/
theorem integrable_Q_density_pow_of_polynomial {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (x : ℝ) (k : Fin (n + 1)) (p : ℕ) :
    Integrable (fun γ => (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ p)
      (reference β (n - k.val)) := by
  have hi := integrable_exp_tilted_H_of_polynomial β M.val A hA hb x k
    ((p : ℝ) * β.val) 0 (mul_nonneg (Nat.cast_nonneg _) β.property.le) β.property
  have hh (γ : JumpTimes (n - k.val)) :
      (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ p =
        (normalization β (n - k.val) / Z M x k) ^ p *
          Real.exp ((p : ℝ) * β.val * H M.val x k γ) := by
    rw [weight, mul_div_right_comm, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  simpa only [zero_mul, zero_add, hh] using
    hi.const_mul ((normalization β (n - k.val) / Z M x k) ^ p)

/-- The partition function is continuous in its starting point on a
polynomial environment, by the source's common tail majorant; R, `conv_Z`. -/
theorem continuous_Z_of_polynomial {β : PositiveReal} {n : ℕ}
    (M : Model β n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (k : Fin (n + 1)) : Continuous (fun x => Z M x k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨g, hg, hbound⟩ := uniform_integrable_exp_H_bound β k A (|x| + 1) β.val
    hA (by positivity) β.property.le
  have hnear : ∀ᶠ y in 𝓝 x, |y| ≤ |x| + 1 := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    change dist y x < 1 at hy
    have hh := abs_add_le (y - x) x
    rw [sub_add_cancel] at hh
    rw [Real.dist_eq] at hy
    linarith only [hh, hy]
  have hi : ContinuousAt (fun y => ∫ γ, weight β M.val y k γ ∂reference β (n - k.val)) x := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Filter.Eventually.of_forall fun y =>
        (Real.continuous_exp.comp ((continuous_H M.val y k).const_mul β.val)).aestronglyMeasurable
    · filter_upwards [hnear] with y hy
      filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
      rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hbound M.val hb y hy γ hγ
    · exact hg
    · exact Filter.Eventually.of_forall fun γ =>
        (Real.continuous_exp.comp ((continuous_H_start M.val k γ).const_mul β.val)).continuousAt
  exact hi.const_mul _

/-- Removing the terminal cutoff recovers the partition function on every
model in its domain; R, `LPcvg_ZR`. Integrability follows from that domain. -/
theorem tendsto_Z_truncation {β : PositiveReal} {n : ℕ} (M : Model β n)
    (x : ℝ) (k : Fin (n + 1)) :
    (∀ R : ℕ, IntegrableOn (weight β M.val x k)
      {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)} (reference β (n - k.val))) ∧
      Filter.Tendsto (fun R : ℕ => normalization β (n - k.val) *
        ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ (R : ℝ)},
          weight β M.val x k γ ∂reference β (n - k.val)) Filter.atTop (𝓝 (Z M x k)) := by
  obtain ⟨hi, ht⟩ := tendsto_integral_terminal_truncation
    (reference β (n - k.val)) (weight β M.val x k) (M.property x k).1
  exact ⟨hi, by simpa only [Z] using ht.const_mul (normalization β (n - k.val))⟩

/-- Pointwise convergence of all environment evaluations gives convergence
of the finite Hamiltonian sum; R, `D_Hloc`, Z, `eq:H`. -/
theorem tendsto_H_of_tendsto {n : ℕ} (B : ℕ → Environment n) (B₀ : Environment n)
    (hB : ∀ i t, Filter.Tendsto (fun r => B r i t) Filter.atTop (𝓝 (B₀ i t)))
    (x : ℝ) (k : Fin (n + 1)) (γ : JumpTimes (n - k.val)) :
    Filter.Tendsto (fun r => H (B r) x k γ) Filter.atTop (𝓝 (H B₀ x k γ)) := by
  unfold H
  exact (hB _ _).add (tendsto_finsetSum _ fun j _ => (hB _ _).sub (hB _ _))

/-- A common polynomial envelope and convergence of the environments imply
L1 convergence of every fixed Hamiltonian exponential insertion;
R, `int_uc`, `wt_L1`. No annealed density bound is assumed. -/
theorem tendsto_integral_weight_sub_of_polynomial (β : PositiveReal) {n : ℕ}
    (B : ℕ → Environment n) (B₀ : Environment n) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r i t, |B r i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |B₀ i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hB : ∀ i t, Filter.Tendsto (fun r => B r i t) Filter.atTop (𝓝 (B₀ i t)))
    (x : ℝ) (k : Fin (n + 1)) (q : ℝ) (hq : 0 ≤ q) :
    (∀ r, Integrable (fun γ =>
      |Real.exp (q * H (B r) x k γ) - Real.exp (q * H B₀ x k γ)|) (reference β (n - k.val))) ∧
      Filter.Tendsto (fun r => ∫ γ,
        |Real.exp (q * H (B r) x k γ) - Real.exp (q * H B₀ x k γ)| ∂reference β (n - k.val))
        Filter.atTop (𝓝 0) := by
  have hi (r : ℕ) : Integrable (fun γ => Real.exp (q * H (B r) x k γ)) (reference β (n - k.val))
    := by
    simpa only [zero_mul, zero_add] using
      integrable_exp_tilted_H_of_polynomial β (B r) A hA (hb r) x k q 0 hq β.property
  have hi₀ : Integrable (fun γ => Real.exp (q * H B₀ x k γ)) (reference β (n - k.val)) := by
    simpa only [zero_mul, zero_add] using
      integrable_exp_tilted_H_of_polynomial β B₀ A hA hb₀ x k q 0 hq β.property
  refine ⟨fun r => ((hi r).sub hi₀).abs, ?_⟩
  obtain ⟨g, hg, hbound⟩ := uniform_integrable_exp_H_bound β k A |x| q hA (abs_nonneg x) hq
  have ht : Filter.Tendsto (fun r => ∫ γ,
      |Real.exp (q * H (B r) x k γ) - Real.exp (q * H B₀ x k γ)| ∂reference β (n - k.val))
      Filter.atTop (𝓝 (∫ _γ : JumpTimes (n - k.val), (0 : ℝ) ∂reference β (n - k.val))) := by
    apply tendsto_integral_of_dominated_convergence (fun γ => 2 * g γ)
    · intro r
      exact ((Real.continuous_exp.comp ((continuous_H (B r) x k).const_mul q)).sub
        (Real.continuous_exp.comp ((continuous_H B₀ x k).const_mul q))).abs.aestronglyMeasurable
    · exact hg.const_mul 2
    · intro r
      filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := hbound (B r) (hb r) x le_rfl γ hγ
      have h0 := hbound B₀ hb₀ x le_rfl γ hγ
      have hh := abs_sub (Real.exp (q * H (B r) x k γ)) (Real.exp (q * H B₀ x k γ))
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hh
      linarith only [hh, h1, h0]
    · exact Filter.Eventually.of_forall fun γ => by
        have hh := (tendsto_H_of_tendsto B B₀ hB x k γ).const_mul q
        have he := Real.continuous_exp.continuousAt.tendsto.comp hh
        have hc : Filter.Tendsto (fun _r : ℕ => Real.exp (q * H B₀ x k γ))
            Filter.atTop (𝓝 (Real.exp (q * H B₀ x k γ))) := tendsto_const_nhds
        simpa only [Function.comp_apply, sub_self, abs_zero] using (he.sub hc).abs
  simpa only [integral_zero] using ht

/-- A deterministic polynomial in the common Brownian envelope bounds the
log partition function on every bounded window; R, `LP_logZRL`.
The lower estimate is Jensen on short tails; the upper estimate is Young
absorption of the sublinear Hamiltonian. -/
theorem uniform_log_Z_bound (β : PositiveReal) {n : ℕ} (k : Fin (n + 1))
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Model β n) (A : ℝ), 1 ≤ A →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x, |x| ≤ K → |Real.log (Z M x k)| ≤ D * (1 + A ^ 4) := by
  obtain ⟨C, hC, hH⟩ := H_polynomial_bound k K hK
  let δ := β.val / 2
  have hδ : 0 < δ := half_pos β.property
  let N := normalization β (n - k.val)
  have hN : 0 < N := inv_pos.mpr (pow_pos β.property _)
  let U : Set (JumpTimes (n - k.val)) := {γ | jump γ (Fin.last (n - k.val)) < 1}
  have hU : MeasurableSet U := by unfold U jump; split <;> exact measurableSet_lt (by fun_prop)
    measurable_const
  have hu := reference_subunit_pos β (n - k.val)
  have hu' : 0 < (reference β (n - k.val)).real U := ENNReal.toReal_pos hu.ne' (measure_ne_top _ _)
  let B : Environment n := fun _ => 0
  have hb (i : Fin (n + 1)) (t : ℝ) : |B i t| ≤ 0 * (1 + |t| ^ (3 / 4 : ℝ)) := by simp [B]
  have hi : Integrable (fun γ => Real.exp (δ * jump γ (Fin.last (n - k.val)))) (reference β (n -
    k.val)) := by
    simpa only [zero_mul, add_zero] using
      integrable_exp_tilted_H_of_polynomial β B 0 le_rfl hb 0 k 0 δ le_rfl (by dsimp only [δ];
        linarith only [β.property])
  let J := N * ∫ γ, Real.exp (δ * jump γ (Fin.last (n - k.val))) ∂reference β (n - k.val)
  have hJ : 0 < J := by
    apply mul_pos hN
    apply (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos
      _).le) hi).2
    have he : Function.support (fun γ : JumpTimes (n - k.val) => Real.exp (δ * jump γ (Fin.last (n -
      k.val)))) = univ := by
      ext γ
      simp only [Function.mem_support, mem_univ, iff_true]
      exact Real.exp_ne_zero _
    rw [he]
    exact hu.trans_le (measure_mono (subset_univ U))
  let b := β.val * C
  have hb' : 0 < b := mul_pos β.property hC
  let d := b ^ 4 / δ ^ 3
  have hd : 0 ≤ d := div_nonneg (pow_nonneg hb'.le _) (pow_nonneg hδ.le _)
  let c := |Real.log J| + |Real.log (N * (reference β (n - k.val)).real U)| + 2 * b + d + 1
  refine ⟨c, by dsimp only [c]; positivity, fun M A hA hbM x hx => ?_⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA4 : A ≤ A ^ 4 := by nlinarith only [hA, sq_nonneg (A - 1), sq_nonneg (A ^ 2 - 1)]
  have hz : 0 < Z M x k := (M.property x k).2
  have hpoint (γ : JumpTimes (n - k.val)) (hγ : γ ∈ closedSimplex (n - k.val)) :
      |H M.val x k γ| ≤ C * A * (1 + jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ)) :=
    hH M.val A hA0 hbM x hx γ hγ
  -- Young's inequality leaves the integrable half of the reference decay.
  have hup : Z M x k ≤ J * Real.exp (b * A + d * A ^ 4) := by
    have hm := integral_mono_ae (M.property x k).1
      (hi.const_mul (Real.exp (b * A + d * A ^ 4))) ?_
    · have hh := mul_le_mul_of_nonneg_left hm hN.le
      simpa only [Z, integral_const_mul, J, N, mul_assoc, mul_comm, mul_left_comm] using hh
    · filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
      have hT := (jump_bounds hγ (Fin.last (n - k.val))).1
      have hy := PathLaws.mul_rpow_three_quarters_le (b * A) δ _ (mul_nonneg hb'.le hA0) hδ hT
      have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpoint γ hγ)) β.property.le
      rw [weight, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [b, d] at *
      rw [mul_pow] at hy
      rw [mul_div_right_comm] at hy
      nlinarith only [hy, hh]
  have hupper : Real.log (Z M x k) ≤ |Real.log J| + b * A + d * A ^ 4 := by
    have hh := Real.log_le_log hz hup
    rw [Real.log_mul hJ.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith only [hh, le_abs_self (Real.log J)]
  -- Jensen on U supplies the lower bound before taking the logarithm.
  have hsection : ∀ᵐ γ ∂(reference β (n - k.val)).restrict U,
      |β.val * H M.val x k γ| ≤ 2 * b * A := by
    filter_upwards [(reference_ae_closedSimplex β _).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hU] with γ hγ hγU
    have hT := (jump_bounds hγ (Fin.last (n - k.val))).1
    have hp : jump γ (Fin.last (n - k.val)) ^ (3 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one hT (le_of_lt hγU) (by norm_num)
    have hh := mul_le_mul_of_nonneg_left (hpoint γ hγ) β.property.le
    rw [abs_mul, abs_of_pos β.property]
    dsimp only [b]
    nlinarith only [hh, mul_nonneg (mul_nonneg (mul_nonneg β.property.le hC.le) hA0) (sub_nonneg.mpr
      hp)]
  have hf : IntegrableOn (fun γ => β.val * H M.val x k γ) U (reference β (n - k.val)) :=
    (integrable_const (2 * b * A)).mono' ((continuous_H M.val x k).const_mul
      β.val).aestronglyMeasurable hsection
  have hl := exp_integral_lower_bound (reference β (n - k.val)) U hu
    (fun γ => β.val * H M.val x k γ) hf (M.property x k).1 (2 * b * A)
      (hsection.mono fun γ hγ => neg_le_of_abs_le hγ)
  have hlo : N * (reference β (n - k.val)).real U * Real.exp (-(2 * b * A)) ≤ Z M x k := by
    simpa only [Z, N, weight, mul_assoc] using mul_le_mul_of_nonneg_left hl hN.le
  have hlower : -(|Real.log (N * (reference β (n - k.val)).real U)| + 2 * b * A) ≤ Real.log (Z M x
    k) := by
    have hh := Real.log_le_log (mul_pos (mul_pos hN hu') (Real.exp_pos _)) hlo
    rw [Real.log_mul (mul_pos hN hu').ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith only [hh, neg_le_abs (Real.log (N * (reference β (n - k.val)).real U))]
  apply abs_le.mpr
  constructor <;> dsimp only [c]
  · nlinarith only [hlower, hA4, hA0, hd, hb', abs_nonneg (Real.log J),
      abs_nonneg (Real.log (N * (reference β (n - k.val)).real U)), sq_nonneg (A ^ 2)]
  · nlinarith only [hupper, hA4, hA0, hd, hb', abs_nonneg (Real.log J),
      abs_nonneg (Real.log (N * (reference β (n - k.val)).real U)), sq_nonneg (A ^ 2)]

/-- Brownian inputs have every natural log-partition moment, uniformly over
bounded starting points, at every level; R, `LP_logZRL`. No independence of
the environment coordinates is needed for this estimate. -/
theorem annealed_log_Z_moments {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β n)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (k : Fin (n + 1)) (K : ℝ) (hK : 0 ≤ K) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |x| ≤ K →
      Integrable (fun M => |Real.log (Z M x k)| ^ p) P ∧
        (∫ M, |Real.log (Z M x k)| ^ p ∂P) ≤ C := by
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : Model β n => (polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨D, hD, hbound⟩ := uniform_log_Z_bound β k K hK
  obtain ⟨hfin, hmom⟩ := polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB
  have hiE : Integrable (fun M => E M ^ (4 * p)) P := by
    simpa only [Real.rpow_natCast] using hmom (4 * p : ℕ) (Nat.cast_nonneg _)
  let g := fun M => (D ^ p * 2 ^ (p - 1)) * (1 + E M ^ (4 * p))
  have hg : Integrable g P := (integrable_const 1 |>.add hiE).const_mul _
  have hg0 (M : Model β n) : 0 ≤ g M := by dsimp only [g]; positivity
  refine ⟨∫ M, g M ∂P, integral_nonneg hg0, fun x hx => ?_⟩
  have hzmeas : Measurable (fun M : Model β n => Real.log (Z M x k)) :=
    ((measurable_Z_F k).1.comp (measurable_id.prodMk measurable_const)).log
  have hmeas : AEStronglyMeasurable (fun M : Model β n => |Real.log (Z M x k)| ^ p) P :=
    (hzmeas.norm.pow_const p).aestronglyMeasurable
  have hdom : ∀ᵐ M ∂P, |Real.log (Z M x k)| ^ p ≤ g M := by
    filter_upwards [hfin] with M hM
    obtain ⟨hE, hb⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    have hh := hbound M (E M) hE hb x hx
    calc
      _ ≤ (D * (1 + E M ^ 4)) ^ p := pow_le_pow_left₀ (abs_nonneg _) hh p
      _ = D ^ p * (1 + E M ^ 4) ^ p := mul_pow _ _ _
      _ ≤ D ^ p * (2 ^ (p - 1) * (1 + E M ^ (4 * p))) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD.le _)
        simpa only [one_pow, ← pow_mul] using add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (pow_nonneg
          ENNReal.toReal_nonneg 4) p
      _ = g M := by dsimp only [g]; ring
  have hi := hg.mono' hmeas (hdom.mono fun M hM => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]; exact hM)
  exact ⟨hi, integral_mono_ae hi hg hdom⟩

/-- Locally uniform environment convergence and a common polynomial
envelope imply compact-uniform L1 convergence of exponential Hamiltonians;
R, `int_uc`, `wt_L1`. The continuous-function norm is the spatial supremum. -/
theorem compact_uniform_weight_convergence (β : PositiveReal) {n : ℕ}
    (B : ℕ → Environment n) (B₀ : Environment n)
    (hconv : Filter.Tendsto B Filter.atTop (𝓝 B₀)) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ r i t, |B r i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (hb₀ : ∀ i t, |B₀ i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)))
    (K : Compacts ℝ) (k : Fin (n + 1)) (q : ℝ) (hq : 0 ≤ q) :
    (∀ r, Integrable (fun γ => ‖expHOn K q (B r) k γ - expHOn K q B₀ k γ‖)
      (reference β (n - k.val))) ∧
      Filter.Tendsto (fun r => ∫ γ, ‖expHOn K q (B r) k γ - expHOn K q B₀ k γ‖
        ∂reference β (n - k.val)) Filter.atTop (𝓝 0) := by
  obtain ⟨R, hR, hKR⟩ := K.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  obtain ⟨g, hg, hbound⟩ := uniform_integrable_exp_H_bound β k A R q hA hR.le hq
  have hx (x : K) : |x.val| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR x.property
  have hc (W : Environment n) : Continuous (fun γ => expHOn K q W k γ) :=
    (continuous_expHOn K q k).comp (continuous_const.prodMk continuous_id)
  have hmeas (r : ℕ) : AEStronglyMeasurable (fun γ =>
      ‖expHOn K q (B r) k γ - expHOn K q B₀ k γ‖) (reference β (n - k.val)) :=
    ((hc (B r)).sub (hc B₀)).norm.aestronglyMeasurable
  have hdom (r : ℕ) : ∀ᵐ γ ∂reference β (n - k.val),
      ‖expHOn K q (B r) k γ - expHOn K q B₀ k γ‖ ≤ 2 * |g γ| := by
    filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    have h1 := hbound (B r) (hb r) x.val (hx x) γ hγ
    have h0 := hbound B₀ hb₀ x.val (hx x) γ hγ
    have hh := abs_sub (Real.exp (q * H (B r) x.val k γ)) (Real.exp (q * H B₀ x.val k γ))
    change |Real.exp (q * H (B r) x.val k γ) - Real.exp (q * H B₀ x.val k γ)| ≤ _
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at hh
    linarith only [hh, h1, h0, le_abs_self (g γ)]
  have hi (r : ℕ) := (hg.abs.const_mul 2).mono' (hmeas r)
    ((hdom r).mono fun γ hγ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hγ)
  refine ⟨hi, ?_⟩
  have ht : Filter.Tendsto (fun r => ∫ γ, ‖expHOn K q (B r) k γ - expHOn K q B₀ k γ‖
      ∂reference β (n - k.val)) Filter.atTop (𝓝 (∫ _γ : JumpTimes (n - k.val), (0 : ℝ) ∂reference β
        (n - k.val))) := by
    apply tendsto_integral_of_dominated_convergence (fun γ => 2 * |g γ|) hmeas (hg.abs.const_mul 2)
    · intro r
      exact (hdom r).mono fun γ hγ => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)];
        exact hγ
    · exact Filter.Eventually.of_forall fun γ => by
        have hh : Filter.Tendsto (fun r => expHOn K q (B r) k γ) Filter.atTop (𝓝 (expHOn K q B₀ k
          γ)) :=
          ((continuous_expHOn K q k).comp (continuous_id.prodMk
            continuous_const)).continuousAt.tendsto.comp hconv
        have hcst : Filter.Tendsto (fun _r : ℕ => expHOn K q B₀ k γ) Filter.atTop (𝓝 (expHOn K q B₀
          k γ)) := tendsto_const_nhds
        simpa only [sub_self, norm_zero] using (hh.sub hcst).norm
  simpa only [integral_zero] using ht

/-- One vanishing tail majorant removes the terminal cutoff uniformly over
bounded starts and every environment with the same polynomial envelope;
R, `int_uc`, `poly_unif`. -/
theorem uniform_terminal_cutoff_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (A K q : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    ∃ g : JumpTimes (n - k.val) → ℝ,
      Integrable g (reference β (n - k.val)) ∧
      (∀ R : ℕ, IntegrableOn g {γ | (R : ℝ) < jump γ (Fin.last (n - k.val))} (reference β (n -
        k.val))) ∧
      Filter.Tendsto (fun R : ℕ => ∫ γ in {γ | (R : ℝ) < jump γ (Fin.last (n - k.val))},
        g γ ∂reference β (n - k.val)) Filter.atTop (𝓝 0) ∧
      ∀ B : Environment n, (∀ i t, |B i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
        ∀ x, |x| ≤ K → ∀ R : ℕ,
          IntegrableOn (fun γ => Real.exp (q * H B x k γ))
            {γ | (R : ℝ) < jump γ (Fin.last (n - k.val))} (reference β (n - k.val)) ∧
          |∫ γ in {γ | (R : ℝ) < jump γ (Fin.last (n - k.val))},
            Real.exp (q * H B x k γ) ∂reference β (n - k.val)| ≤
            ∫ γ in {γ | (R : ℝ) < jump γ (Fin.last (n - k.val))}, g γ ∂reference β (n - k.val) := by
  obtain ⟨g, hg, hb⟩ := uniform_integrable_exp_H_bound β k A K q hA hK hq
  have hc : Continuous (fun γ : JumpTimes (n - k.val) => jump γ (Fin.last (n - k.val))) := by
    unfold jump
    split <;> fun_prop
  have hu : (⋂ R : ℕ, {γ : JumpTimes (n - k.val) | (R : ℝ) < jump γ (Fin.last (n - k.val))}) = ∅
    := by
    ext γ
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    obtain ⟨R, hR⟩ := exists_nat_ge (jump γ (Fin.last (n - k.val)))
    exact fun h => (not_lt.mpr hR) (h R)
  have hm : Antitone (fun R : ℕ => {γ : JumpTimes (n - k.val) | (R : ℝ) < jump γ (Fin.last (n -
    k.val))}) := by
    intro R S hRS γ hγ
    change (S : ℝ) < jump γ (Fin.last (n - k.val)) at hγ
    change (R : ℝ) < jump γ (Fin.last (n - k.val))
    exact lt_of_le_of_lt (Nat.cast_le.mpr hRS) hγ
  have ht := tendsto_setIntegral_of_antitone (fun R : ℕ => (isOpen_lt continuous_const
    hc).measurableSet)
    hm ⟨0, hg.abs.integrableOn⟩
  refine ⟨fun γ => |g γ|, hg.abs, fun _ => hg.abs.integrableOn, ?_, fun B hB x hx R => ?_⟩
  · simpa only [hu, Measure.restrict_empty, integral_zero_measure] using ht
  · have hi : Integrable (fun γ => Real.exp (q * H B x k γ)) (reference β (n - k.val)) := by
      simpa only [zero_mul, zero_add] using
        integrable_exp_tilted_H_of_polynomial β B A hA hB x k q 0 hq β.property
    refine ⟨hi.integrableOn, ?_⟩
    rw [abs_of_nonneg (integral_nonneg fun γ => (Real.exp_pos _).le)]
    apply integral_mono_ae hi.integrableOn hg.abs.integrableOn
    filter_upwards [(reference_ae_closedSimplex β (n - k.val)).filter_mono (ae_mono
      Measure.restrict_le_self)] with γ hγ
    exact (hb B hB x hx γ hγ).trans (le_abs_self _)

/-- The log-partition envelope is uniform over all terminal cutoffs at
least one; R, `LP_logZRL`. Integrability and positivity are produced. -/
theorem uniform_log_Z_cutoff_bound (β : PositiveReal) {n : ℕ} (k : Fin (n + 1))
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Model β n) (A : ℝ), 1 ≤ A →
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) → ∀ x, |x| ≤ K → ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (weight β M.val x k) {γ | jump γ (Fin.last (n - k.val)) ≤ R} (reference β (n -
        k.val)) ∧
      0 < normalization β (n - k.val) * ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ R},
        weight β M.val x k γ ∂reference β (n - k.val) ∧
      |Real.log (normalization β (n - k.val) * ∫ γ in {γ | jump γ (Fin.last (n - k.val)) ≤ R},
        weight β M.val x k γ ∂reference β (n - k.val))| ≤ D * (1 + A ^ 4) := by
  obtain ⟨D, hD, hlog⟩ := uniform_log_Z_bound β k K hK
  obtain ⟨C, hC, hshort⟩ := short_tail_H_bound β k K hK
  let μ := reference β (n - k.val)
  let U : Set (JumpTimes (n - k.val)) := {γ | jump γ (Fin.last (n - k.val)) < 1}
  let N := normalization β (n - k.val)
  have hN : 0 < N := inv_pos.mpr (pow_pos β.property _)
  have hU : MeasurableSet U := by unfold U jump; split <;> exact measurableSet_lt (by fun_prop)
    measurable_const
  have hu : 0 < μ U := reference_subunit_pos β (n - k.val)
  let c := N * μ.real U
  have hc : 0 < c := mul_pos hN (ENNReal.toReal_pos hu.ne' (measure_ne_top _ _))
  refine ⟨D + |Real.log c| + C + 1, by positivity, fun M A hA hb x hx R hR => ?_⟩
  let S : Set (JumpTimes (n - k.val)) := {γ | jump γ (Fin.last (n - k.val)) ≤ R}
  have hUS : U ⊆ S := fun γ hγ => le_trans (le_of_lt hγ) hR
  have hrestrict : (μ.restrict S).restrict U = μ.restrict U := by
    rw [Measure.restrict_restrict hU, inter_eq_left.mpr hUS]
  have hmass : (μ.restrict S) U = μ U := by
    rw [Measure.restrict_apply hU, inter_eq_left.mpr hUS]
  have hi := (M.property x k).1.integrableOn (s := S)
  have hbound := hshort M.val A (zero_le_one.trans hA) hb x hx
  have hbound' : ∀ᵐ γ ∂(μ.restrict S).restrict U, |β.val * H M.val x k γ| ≤ C * A :=
    hrestrict.symm ▸ hbound
  have hf : IntegrableOn (fun γ => β.val * H M.val x k γ) U (μ.restrict S) :=
    (integrable_const (C * A)).mono' ((continuous_H M.val x k).const_mul β.val).aestronglyMeasurable
      hbound'
  have hj := exp_integral_lower_bound (μ.restrict S) U (hmass.symm ▸ hu)
    (fun γ => β.val * H M.val x k γ) hf hi (C * A)
      (hbound'.mono fun γ hγ => neg_le_of_abs_le hγ)
  have hj' : c * Real.exp (-(C * A)) ≤ N * ∫ γ in S, weight β M.val x k γ ∂μ := by
    have hh := mul_le_mul_of_nonneg_left hj hN.le
    simpa only [measureReal_def, hmass, weight, c, mul_assoc] using hh
  have hpos : 0 < N * ∫ γ in S, weight β M.val x k γ ∂μ :=
    (mul_pos hc (Real.exp_pos _)).trans_le hj'
  refine ⟨hi, hpos, ?_⟩
  have hup : N * ∫ γ in S, weight β M.val x k γ ∂μ ≤ Z M x k :=
    mul_le_mul_of_nonneg_left (setIntegral_le_integral (M.property x k).1
      (Filter.Eventually.of_forall fun γ => (Real.exp_pos _).le)) hN.le
  have hlo : -(|Real.log c| + C * A) ≤ Real.log (N * ∫ γ in S, weight β M.val x k γ ∂μ) := by
    have hh := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hj'
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith only [hh, neg_le_abs (Real.log c)]
  have hhi := (Real.log_le_log hpos hup).trans ((le_abs_self _).trans (hlog M A hA hb x hx))
  have hA4 : A ≤ A ^ 4 := by nlinarith only [hA, sq_nonneg (A - 1), sq_nonneg (A ^ 2 - 1)]
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo, hhi, hA4, hD, hC, abs_nonneg (Real.log c), sq_nonneg (A ^ 2)]

/-- Rescaling the pinned convolution gives its unscaled-kernel formula;
R, `Beps_path`, Z, `eq:mollification`. Both integrals are integrable. -/
theorem mollification_change_variable {n : ℕ} (B : Environment n) (i : Fin (n + 1))
    (φ : ℝ → ℝ) (hφ : StationaryOneLevel.is_mollifier φ) (ε : PositiveReal) (t : ℝ) :
    Integrable (fun r => ε.val⁻¹ * φ (r / ε.val) * (B i (t - r) - B i (-r))) ∧
    Integrable (fun r => φ r * (B i (t - ε.val * r) - B i (-(ε.val * r)))) ∧
    (∫ r, ε.val⁻¹ * φ (r / ε.val) * (B i (t - r) - B i (-r))) =
      ∫ r, φ r * (B i (t - ε.val * r) - B i (-(ε.val * r))) := by
  have hi := ((StationaryOneLevel.continuous_mollification_provider φ hφ ε).1
    (fun _ : Fin 2 => B i) 0 t).1
  have hu : Integrable (fun r => φ r * (B i (t - ε.val * r) - B i (-(ε.val * r)))) :=
    ((hφ.1.continuous).mul (by fun_prop)).integrable_of_hasCompactSupport hφ.2.2.1.mul_right
  refine ⟨hi, hu, ?_⟩
  let g := fun r => φ r * (B i (t - ε.val * r) - B i (-(ε.val * r)))
  have hg (r : ℝ) : g (ε.val⁻¹ * r) = φ (r / ε.val) * (B i (t - r) - B i (-r)) := by
    dsimp only [g]
    rw [mul_inv_cancel_left₀ ε.property.ne']
    rw [div_eq_mul_inv, mul_comm ε.val⁻¹ r]
  calc
    _ = ε.val⁻¹ * ∫ r, g (ε.val⁻¹ * r) := by
      rw [← integral_const_mul]
      apply integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      rw [hg, mul_assoc]
    _ = ε.val⁻¹ * (ε.val * ∫ r, g r) := by
      rw [Measure.integral_comp_inv_mul_left, abs_of_pos ε.property, smul_eq_mul]
    _ = _ := inv_mul_cancel_left₀ ε.property.ne' _

end PathLaws.StationaryOCY
