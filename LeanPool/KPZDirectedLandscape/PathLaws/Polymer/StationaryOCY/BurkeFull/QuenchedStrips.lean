/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.ReferenceStrips
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Quenched strips -/

@[expose] public section

/-!
# Quenched density bounds for small diagonals

Z, `eq:small-diagonal`, and the cited R, Proposition C.1 and Lemma C.2.
The polynomial envelope bounds the squared weight, while the positive
compact partition bound controls its normalization.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Pairing

/-- One polynomial envelope gives a uniform square-integrable reference
density on bounded starts; Z, `eq:small-diagonal`, R, `int_uc`, `Z_low`. -/
theorem uniform_density_sq_bound (β : PositiveReal) {n : ℕ}
    (k : Fin (n + 1)) (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Model β n,
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x, |x| ≤ R →
        Integrable (fun γ =>
          (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ 2)
          (reference β (n - k.val)) ∧
        (∫ γ,
          (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ 2
          ∂reference β (n - k.val)) ≤ C := by
  -- R's exponential Hamiltonian bound applies with twice the inverse temperature.
  obtain ⟨g, hg, hweight⟩ := uniform_integrable_exp_H_bound β k A R (2 * β.val)
    (zero_le_one.trans hA) hR (mul_nonneg (by norm_num) β.property.le)
  -- A single strictly positive lower partition bound controls every denominator.
  obtain ⟨c, hc, hlower⟩ := uniform_Z_lower_bound β k A R hA hR
  let N := normalization β (n - k.val)
  have hN : 0 ≤ N := inv_nonneg.mpr (pow_nonneg β.property.le _)
  let D := (N / c) ^ 2
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨D * ∫ γ, |g γ| ∂reference β (n - k.val),
    mul_nonneg hD (integral_nonneg fun _ => abs_nonneg _), fun M hb x hx => ?_⟩
  have hz : 0 < Z M x k := (M.property x k).2
  have hm : Measurable (fun γ =>
      (N * weight β M.val x k γ / Z M x k) ^ 2) := by
    have hh := (continuous_H M.val x k).measurable
    unfold weight
    fun_prop
  have hpoint : ∀ᵐ γ ∂reference β (n - k.val),
      (N * weight β M.val x k γ / Z M x k) ^ 2 ≤ D * |g γ| := by
    filter_upwards [reference_ae_closedSimplex β (n - k.val)] with γ hγ
    have he : (weight β M.val x k γ) ^ 2 =
        Real.exp ((2 * β.val) * H M.val x k γ) := by
      rw [weight, pow_two, ← Real.exp_add]
      congr 1
      ring
    have hratio : (N / Z M x k) ^ 2 ≤ (N / c) ^ 2 := by
      gcongr
      exact hlower M hb x hx
    calc
      _ = (N / Z M x k) ^ 2 * (weight β M.val x k γ) ^ 2 := by ring
      _ = (N / Z M x k) ^ 2 * Real.exp ((2 * β.val) * H M.val x k γ) := by rw [he]
      _ ≤ D * |g γ| := mul_le_mul hratio
        ((hweight M.val hb x hx γ hγ).trans (le_abs_self _))
        (Real.exp_nonneg _) hD
  have hi : Integrable (fun γ => (N * weight β M.val x k γ / Z M x k) ^ 2)
      (reference β (n - k.val)) := by
    apply (hg.abs.const_mul D).mono' hm.aestronglyMeasurable
    filter_upwards [hpoint] with γ hγ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hγ
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ γ, D * |g γ| ∂reference β (n - k.val) :=
      integral_mono_ae hi (hg.abs.const_mul D) hpoint
    _ = _ := integral_const_mul _ _

/-- Cauchy–Schwarz controls a nonnegative density on a small reference set;
Z, `eq:small-diagonal`. -/
theorem density_small_set_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (d : E → ℝ)
    (hd : AEStronglyMeasurable d μ) (hd0 : ∀ z, 0 ≤ d z)
    (hd2 : Integrable (fun z => d z ^ 2) μ) (s : Set E) (hs : MeasurableSet s) :
    Integrable d μ ∧ (∫ z in s, d z ∂μ) ≤
      (∫ z, d z ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ s).toReal ^ (1 / 2 : ℝ) := by
  -- Apply the two-exponent Hölder inequality to the density and the set indicator.
  have hdLp : MemLp d (ENNReal.ofReal (2 : ℝ)) μ := by
    norm_num only [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hd).2 hd2
  have hsLp : MemLp (s.indicator (fun _ : E => (1 : ℝ)))
      (ENNReal.ofReal (2 : ℝ)) μ :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  refine ⟨hdLp.integrable (by norm_num), ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hd0)
    (Eventually.of_forall fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    hdLp hsLp
  have he : (fun z => d z * s.indicator (fun _ : E => (1 : ℝ)) z) = s.indicator d := by
    funext z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz, indicator_of_mem hz, mul_one]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  have he2 : (fun z => (s.indicator (fun _ : E => (1 : ℝ)) z) ^ (2 : ℝ)) =
      s.indicator (fun _ : E => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz, Real.one_rpow]
    · rw [indicator_of_notMem hz, Real.zero_rpow (by norm_num)]
  rw [he, integral_indicator hs, he2, integral_indicator_const _ hs] at hh
  simpa only [Real.rpow_two, one_div, smul_eq_mul, mul_one, measureReal_def] using hh

private theorem withDensity_small_set_bound {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (d : E → ℝ)
    (hd : AEStronglyMeasurable d μ) (hd0 : ∀ z, 0 ≤ d z)
    (hi : Integrable d μ) (hi2 : Integrable (fun z => d z ^ 2) μ)
    (s : Set E) (hs : MeasurableSet s) :
    ((μ.withDensity (fun z => ENNReal.ofReal (d z))) s).toReal ≤
      (∫ z, d z ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ s).toReal ^ (1 / 2 : ℝ) := by
  have hn : 0 ≤ ∫ z in s, d z ∂μ := integral_nonneg hd0
  have hr : ENNReal.ofReal (∫ z in s, d z ∂μ) =
      ∫⁻ z in s, ENNReal.ofReal (d z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hd0)
  rw [withDensity_apply _ hs, ← hr, ENNReal.toReal_ofReal hn]
  exact (density_small_set_bound μ d hd hd0 hi2 s hs).2

/-- Cauchy–Schwarz for the actual two-replica Gibbs law, with explicit
reference square integrability; Z, `eq:small-diagonal`. -/
theorem product_Q_small_set_bound {β : PositiveReal} {n : ℕ}
    (M : Model β n) (x y : ℝ) (k l : Fin (n + 1))
    (hk : Integrable (fun γ =>
      (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ 2)
      (reference β (n - k.val)))
    (hl : Integrable (fun γ =>
      (normalization β (n - l.val) * weight β M.val y l γ / Z M y l) ^ 2)
      (reference β (n - l.val)))
    (s : Set (JumpTimes (n - k.val) × JumpTimes (n - l.val)))
    (hs : MeasurableSet s) :
    (((Q M x k).prod (Q M y l)) s).toReal ≤
      ((∫ γ,
        (normalization β (n - k.val) * weight β M.val x k γ / Z M x k) ^ 2
        ∂reference β (n - k.val)) *
       (∫ γ,
        (normalization β (n - l.val) * weight β M.val y l γ / Z M y l) ^ 2
        ∂reference β (n - l.val))) ^ (1 / 2 : ℝ) *
      (((reference β (n - k.val)).prod (reference β (n - l.val))) s).toReal ^
        (1 / 2 : ℝ) := by
  let d := fun γ => normalization β (n - k.val) * weight β M.val x k γ / Z M x k
  let e := fun γ => normalization β (n - l.val) * weight β M.val y l γ / Z M y l
  let μ := reference β (n - k.val)
  let ν := reference β (n - l.val)
  have hd : Measurable d := by
    have hh := (continuous_H M.val x k).measurable
    dsimp only [d, weight]
    fun_prop
  have he : Measurable e := by
    have hh := (continuous_H M.val y l).measurable
    dsimp only [e, weight]
    fun_prop
  have hd0 : ∀ γ, 0 ≤ d γ := (Q_is_probability_density M x k).1
  have he0 : ∀ γ, 0 ≤ e γ := (Q_is_probability_density M y l).1
  have hi : Integrable (fun z => d z.1 * e z.2) (μ.prod ν) :=
    (Q_probability M x k).1.mul_prod (Q_probability M y l).1
  have hi2 : Integrable (fun z => (d z.1 * e z.2) ^ 2) (μ.prod ν) := by
    simpa only [mul_pow] using hk.mul_prod hl
  have hp : (Q M x k).prod (Q M y l) =
      (μ.prod ν).withDensity (fun z => ENNReal.ofReal (d z.1 * e z.2)) := by
    change (μ.withDensity (fun γ => ENNReal.ofReal (d γ))).prod
      (ν.withDensity (fun γ => ENNReal.ofReal (e γ))) = _
    rw [prod_withDensity hd.ennreal_ofReal he.ennreal_ofReal]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hd0 z.1)).symm
  rw [hp]
  have hh := withDensity_small_set_bound (μ.prod ν) (fun z => d z.1 * e z.2)
    ((hd.comp measurable_fst).mul (he.comp measurable_snd)).aestronglyMeasurable
    (fun z => mul_nonneg (hd0 z.1) (he0 z.2)) hi hi2 s hs
  have hprod : (∫ z, (d z.1 * e z.2) ^ 2 ∂μ.prod ν) =
      (∫ γ, d γ ^ 2 ∂μ) * (∫ γ, e γ ^ 2 ∂ν) := by
    simp_rw [mul_pow]
    exact integral_prod_mul (fun γ => d γ ^ 2) (fun γ => e γ ^ 2)
  rw [hprod] at hh
  exact hh

/-- The two-replica small-set estimate is uniform under a common polynomial
envelope and bounded starts; Z, `eq:small-diagonal`. -/
theorem uniform_product_Q_small_set_bound (β : PositiveReal) {n : ℕ}
    (k l : Fin (n + 1)) (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Model β n,
      (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x y, |x| ≤ R → |y| ≤ R →
      ∀ s : Set (JumpTimes (n - k.val) × JumpTimes (n - l.val)),
        MeasurableSet s →
        (((Q M x k).prod (Q M y l)) s).toReal ≤
          C * (((reference β (n - k.val)).prod
            (reference β (n - l.val))) s).toReal ^ (1 / 2 : ℝ) := by
  obtain ⟨Ck, hCk, hk⟩ := uniform_density_sq_bound β k A R hA hR
  obtain ⟨Cl, hCl, hl⟩ := uniform_density_sq_bound β l A R hA hR
  refine ⟨(Ck * Cl) ^ (1 / 2 : ℝ), Real.rpow_nonneg (mul_nonneg hCk hCl) _,
    fun M hb x y hx hy s hs => ?_⟩
  obtain ⟨hik, hbk⟩ := hk M hb x hx
  obtain ⟨hil, hbl⟩ := hl M hb y hy
  apply (product_Q_small_set_bound M x y k l hik hil s hs).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  apply Real.rpow_le_rpow
    (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    (mul_le_mul hbk hbl (integral_nonneg fun _ => sq_nonneg _) hCk) (by norm_num)

/-- The quenched product strip bound is uniform over bounded starts and all
environments with one polynomial envelope; Z, `eq:small-diagonal`. -/
theorem uniform_product_Q_strip_bound (β : PositiveReal) {n : ℕ}
    (k l : Fin (n + 1)) (i : Fin (n - k.val + 1))
    (j : Fin (n - l.val + 1)) (hij : 0 < i.val ∨ 0 < j.val)
    (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Model β n,
      (∀ r t, |M.val r t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
      ∀ x y, |x| ≤ R → |y| ≤ R → ∀ a δ : ℝ, 0 ≤ δ →
        (((Q M x k).prod (Q M y l))
          {z | |a + jump z.1 i - jump z.2 j| ≤ δ}).toReal ≤
          C * δ ^ (1 / 2 : ℝ) := by
  -- The reference-coordinate density estimate contributes a linear strip width.
  obtain ⟨D, hD, hd⟩ := reference_product_strip_real_bound β i j hij
  -- Cauchy–Schwarz upgrades reference strips to the quenched law.
  obtain ⟨C, hC, hc⟩ := uniform_product_Q_small_set_bound β k l A R hA hR
  refine ⟨C * D ^ (1 / 2 : ℝ), mul_nonneg hC (Real.rpow_nonneg hD _),
    fun M hb x y hx hy a δ hδ => ?_⟩
  have hm : Measurable (fun z : JumpTimes (n - k.val) × JumpTimes (n - l.val) =>
      a + jump z.1 i - jump z.2 j) :=
    (measurable_const.add ((measurable_jump i).comp measurable_fst)).sub
      ((measurable_jump j).comp measurable_snd)
  have hs : MeasurableSet {z : JumpTimes (n - k.val) × JumpTimes (n - l.val) |
      |a + jump z.1 i - jump z.2 j| ≤ δ} := measurableSet_le hm.norm measurable_const
  calc
    _ ≤ C * ((((reference β (n - k.val)).prod (reference β (n - l.val)))
        {z | |a + jump z.1 i - jump z.2 j| ≤ δ}).toReal) ^ (1 / 2 : ℝ) :=
      hc M hb x y hx hy _ hs
    _ ≤ C * (D * δ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg (hd a δ hδ) (by norm_num)) hC
    _ = _ := by rw [Real.mul_rpow hD hδ, mul_assoc]

/-- Every coordinate term in the covariance sum is integrable;
Z, `eq:covariance-kernel`. -/
theorem coordinate_integrable {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ)
    (i : Fin (n - k.val + 1)) (j : Fin (n + 1)) :
    Integrable (fun z => ψ.val (y + jump z.1 i - x - jump z.2 j))
      ((Q M y k).prod (Q M x 0)) := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : IsProbabilityMeasure (Q M x 0) := (Q_probability M x 0).2
  have hm : Measurable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
      ψ.val (y + jump z.1 i - x - jump z.2 j)) := ψ.property.1.comp (((measurable_const.add
    ((measurable_jump i).comp measurable_fst)).sub measurable_const).sub
      ((measurable_jump j).comp measurable_snd))
  exact Integrable.of_bound hm.aestronglyMeasurable (1 / 2)
    (Eventually.of_forall fun z => ψ.property.2 _)

/-- Linearity expands the guarded covariance integral into its coordinate
pairings and anchored terminal term; Z, `eq:covariance-kernel`. -/
theorem kernel_expansion {β : PositiveReal} {n : ℕ}
    (M : Model β n) (ψ : Primitive) (k : Fin (n + 1)) (x y : ℝ) :
    let E := fun (i : Fin (n - k.val + 1)) (j : Fin (n + 1)) =>
      ∫ z, ψ.val (y + jump z.1 i - x - jump z.2 j)
        ∂(Q M y k).prod (Q M x 0)
    (∀ (i : Fin (n - k.val + 1)) (j : Fin (n + 1)),
      Integrable (fun z => ψ.val (y + jump z.1 i - x - jump z.2 j))
        ((Q M y k).prod (Q M x 0))) ∧
    Integrable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
      ψ.val (x + jump z.2 (Fin.last n))) ((Q M y k).prod (Q M x 0)) ∧
    K M ψ k x y =
      (∑ j : Fin (n - k.val),
        (E j.succ ⟨k.val + j.val + 1, by omega⟩ -
        E j.castSucc ⟨k.val + j.val + 1, by omega⟩ -
        E j.succ ⟨k.val + j.val, by omega⟩ +
        E j.castSucc ⟨k.val + j.val, by omega⟩)) +
      E (Fin.last (n - k.val)) (Fin.last n) +
      ∫ z, ψ.val (x + jump z.2 (Fin.last n)) ∂(Q M y k).prod (Q M x 0) := by
  have : IsProbabilityMeasure (Q M y k) := (Q_probability M y k).2
  have : @IsProbabilityMeasure (JumpTimes n) _ (Q M x 0) := (Q_probability M x 0).2
  let μ : Measure (JumpTimes (n - k.val) × JumpTimes n) := (Q M y k).prod (Q M x 0)
  have : IsProbabilityMeasure μ :=
    @Measure.prod.instIsProbabilityMeasure (JumpTimes (n - k.val)) (JumpTimes n) _ _
      (Q M y k) (Q M x 0) (Q_probability M y k).2 (Q_probability M x 0).2
  let f := fun (i : Fin (n - k.val + 1)) (j : Fin (n + 1))
      (z : JumpTimes (n - k.val) × JumpTimes n) =>
    ψ.val (y + jump z.1 i - x - jump z.2 j)
  let b := fun (j : Fin (n - k.val)) (z : JumpTimes (n - k.val) × JumpTimes n) =>
    f j.succ ⟨k.val + j.val + 1, by omega⟩ z -
    f j.castSucc ⟨k.val + j.val + 1, by omega⟩ z -
    f j.succ ⟨k.val + j.val, by omega⟩ z + f j.castSucc ⟨k.val + j.val, by omega⟩ z
  have hc (i) (j) : Integrable (f i j) μ := coordinate_integrable M ψ k x y i j
  have hb (j : Fin (n - k.val)) : Integrable (b j) μ :=
    (((hc j.succ _).sub (hc j.castSucc _)).sub (hc j.succ _)).add (hc j.castSucc _)
  have ha : Integrable (fun z : JumpTimes (n - k.val) × JumpTimes n =>
      ψ.val (x + jump z.2 (Fin.last n))) μ :=
    Integrable.of_bound (ψ.property.1.comp (measurable_const.add
      ((measurable_jump _).comp measurable_snd))).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun z => ψ.property.2 _)
  refine ⟨fun i j => hc i j, ha, ?_⟩
  change (∫ z, (∑ j, b j z) + f (Fin.last _) (Fin.last _) z +
      ψ.val (x + jump z.2 (Fin.last n)) ∂μ) =
    (∑ j : Fin (n - k.val),
      ((∫ z, f j.succ ⟨k.val + j.val + 1, by omega⟩ z ∂μ) -
        (∫ z, f j.castSucc ⟨k.val + j.val + 1, by omega⟩ z ∂μ) -
        (∫ z, f j.succ ⟨k.val + j.val, by omega⟩ z ∂μ) +
        (∫ z, f j.castSucc ⟨k.val + j.val, by omega⟩ z ∂μ))) +
      (∫ z, f (Fin.last _) (Fin.last _) z ∂μ) +
      (∫ z, ψ.val (x + jump z.2 (Fin.last n)) ∂μ)
  have hsum : Integrable (fun z => ∑ j, b j z) μ :=
    integrable_finsetSum Finset.univ fun j _ => hb j
  rw [integral_add (f := fun z => (∑ j, b j z) + f (Fin.last _) (Fin.last _) z)
      (g := fun z => ψ.val (x + jump z.2 (Fin.last n))) (hsum.add (hc _ _)) ha,
    integral_add (f := fun z => ∑ j, b j z) (g := f (Fin.last _) (Fin.last _)) hsum (hc _ _),
    integral_finsetSum Finset.univ fun j _ => hb j]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  let p : Fin (n + 1) := ⟨k.val + j.val + 1, by omega⟩
  let q : Fin (n + 1) := ⟨k.val + j.val, by omega⟩
  change (∫ z, f j.succ p z - f j.castSucc p z - f j.succ q z + f j.castSucc q z ∂μ) = _
  rw [integral_add (f := fun z => f j.succ p z - f j.castSucc p z - f j.succ q z)
      (g := f j.castSucc q) (((hc j.succ p).sub (hc j.castSucc p)).sub (hc j.succ q))
      (hc j.castSucc q),
    integral_sub (f := fun z => f j.succ p z - f j.castSucc p z) (g := f j.succ q)
      ((hc j.succ p).sub (hc j.castSucc p)) (hc j.succ q),
    integral_sub (f := f j.succ p) (g := f j.castSucc p) (hc j.succ p) (hc j.castSucc p)]

end PathLaws.StationaryOCY.BF.Pairing
