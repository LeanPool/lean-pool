/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ExplicitDensityProductAux
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ExplicitDensityAux

/-! # Explicit density product -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Stochastic Riemann sums against a continuous Brownian integral
converge to the integral with the multiplied coefficient. This extends
the merged Brownian left-sum theorem for the product rule in [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_weighted_leftEndpointSum_bounded {Ω ι : Type*} {mΩ :
  MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ :
    Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace
      ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J H F : Iic T → Ω → ℝ} (hI :
      IsContinuousBrownianIntegral hB i f I) (hJ : IsContinuousBrownianIntegral
    hB i g J) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1,
        hz⟩ z.2) (hg :
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
    g.val z = F ⟨z.1, hz⟩ z.2 * H ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hFa : ∀ u,
      Measurable[ℱ u.val] (F u)) (hHc : ∀ᵐ ω ∂P, Continuous
    (fun u => H u ω)) (hFc : ∀ᵐ ω ∂P, Continuous (fun u => F u ω)) (C D : ℝ) (hC : 0 ≤ C) (hD : 0
      ≤ D) (hHb : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) (hFb : ∀ᵐ ω
    ∂P, ∀ u, |F u ω| ≤ D) (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0))
      : TendstoInMeasure P (fun n ω => ∑ k : Fin (p
    n).count, F ((p n).point k.castSucc) ω * (I ((p n).point k.succ) ω - I ((p n).point k.castSucc)
      ω)) atTop (J ⟨T, le_rfl⟩) := by
  have : IsProbabilityMeasure P := hB.probability
  let A := fun n ω => ∑ k : Fin (p n).count,
    F ((p n).point k.castSucc) ω *
      (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω -
        H ((p n).point k.castSucc) ω *
          (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i))
  let Q := fun n ω => ∑ k : Fin (p n).count,
    (F ((p n).point k.castSucc) ω * H ((p n).point k.castSucc) ω) *
      (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)
  -- The centered freezing errors vanish by orthogonality of disjoint cells.
  have hA := hI.tendsto_weighted_freezing_error hf hHa hHc C hC hHb F hFa D hD hFb p hp
  have hproduct_bound : ∀ᵐ ω ∂P, ∀ u, |F u ω * H u ω| ≤ D * C := by
    filter_upwards [hHb, hFb] with ω hb hfω u
    rw [abs_mul]
    exact mul_le_mul (hfω u) (hb u) (abs_nonneg _) hD
  -- The merged P16 theorem identifies the Brownian sums of the product coefficient.
  have hQ := hJ.tendsto_leftEndpointSum (fun u ω => F u ω * H u ω)
    (fun u => (hFa u).mul (hHa u))
    (hFc.and hHc |>.mono (fun _ h => h.1.mul h.2)) (D * C) (mul_nonneg hD hC)
    hproduct_bound hg p hp
  have hmI u : Measurable (I u) := (hI.1 u).mono (ℱ.le _) le_rfl
  have hmF u : Measurable (F u) := (hFa u).mono (ℱ.le _) le_rfl
  have hmH u : Measurable (H u) := (hHa u).mono (ℱ.le _) le_rfl
  have hmB u : Measurable (fun ω => B u ω i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ((hB.adapted u).mono (ℱ.le _)
      le_rfl)
  have hmA n : Measurable (A n) := Finset.measurable_sum _ (fun k _ =>
    (hmF _).mul (((hmI _).sub (hmI _)).sub ((hmH _).mul ((hmB _).sub (hmB _)))))
  have hmQ n : Measurable (Q n) := Finset.measurable_sum _ (fun k _ =>
    ((hmF _).mul (hmH _)).mul ((hmB _).sub (hmB _)))
  have hadd := tendstoInMeasure_real_binary A Q (fun _ => 0) (J ⟨T, le_rfl⟩)
    hmA hmQ hA hQ (fun z => z.1 + z.2) (by fun_prop)
  have he n ω : A n ω + Q n ω = ∑ k : Fin (p n).count,
      F ((p n).point k.castSucc) ω *
        (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω) := by
    dsimp only [A, Q]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simpa only [he, zero_add] using hadd

/-- Covariation of continuous Brownian integrals is the time integral of
their coefficient covariance. Freezing the coefficients reduces this to
the merged Brownian quadratic-sum result of [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_covariation_bounded {Ω ι : Type*} {mΩ : MeasurableSpace
  Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration
    ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB :
      IsBrownianVectorOn ℱ a T B P} {i j : ι} {f g :
    elementaryIntegralDomain ℱ T P} {I J H K : Iic T → Ω → ℝ} (hI : IsContinuousBrownianIntegral hB
      i f I) (hJ : IsContinuousBrownianIntegral hB j g
    J) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2) (hg : ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, g.val z
    = K ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hKa : ∀ u, Measurable[ℱ u.val] (K u))
      (hHc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) (hKc :
    ∀ᵐ ω ∂P, Continuous (fun u => K u ω)) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hHb : ∀ᵐ ω ∂P, ∀ u,
      |H u ω| ≤ C) (hKb : ∀ᵐ ω ∂P, ∀ u, |K u ω| ≤ D) (p :
    ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) : (∀ᵐ ω ∂P,
      Integrable (fun u => a i j * (H u ω * K u ω))
    (occupationTimeMeasure T)) ∧ TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω) * (J
    ((p n).point k.succ) ω - J ((p n).point k.castSucc) ω)) atTop (fun ω => ∫ u, a i j * (H u ω * K
      u ω) ∂occupationTimeMeasure T) := by
  have : IsProbabilityMeasure P := hB.probability
  let A := fun n (k : Fin (p n).count) ω => H ((p n).point k.castSucc) ω *
    (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)
  let V := fun n (k : Fin (p n).count) ω => K ((p n).point k.castSucc) ω *
    (B ((p n).point k.succ) ω j - B ((p n).point k.castSucc) ω j)
  let R := fun n (k : Fin (p n).count) ω =>
    I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω - A n k ω
  let S := fun n (k : Fin (p n).count) ω =>
    J ((p n).point k.succ) ω - J ((p n).point k.castSucc) ω - V n k ω
  have hmB k u : Measurable (fun ω => B u ω k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp ((hB.adapted u).mono (ℱ.le _)
      le_rfl)
  have hmA n k : Measurable (A n k) := ((hHa _).mono (ℱ.le _) le_rfl).mul ((hmB i _).sub (hmB i _))
  have hmV n k : Measurable (V n k) := ((hKa _).mono (ℱ.le _) le_rfl).mul ((hmB j _).sub (hmB j _))
  have hmR n k : Measurable (R n k) :=
    (((hI.1 _).mono (ℱ.le _) le_rfl).sub ((hI.1 _).mono (ℱ.le _) le_rfl)).sub (hmA n k)
  have hmS n k : Measurable (S n k) :=
    (((hJ.1 _).mono (ℱ.le _) le_rfl).sub ((hJ.1 _).mono (ℱ.le _) le_rfl)).sub (hmV n k)
  -- The exact cell isometry makes the two freezing-error energies negligible.
  have hR := hI.tendsto_freezing_error_energy hf hHa hHc C hC hHb p hp
  have hS := hJ.tendsto_freezing_error_energy hg hKa hKc D hD hKb p hp
  have hA := (hB.tendsto_frozen_integrand_energy i H hHa hHc C hHb p hp).2
  have hV := (hB.tendsto_frozen_integrand_energy j K hKa hKc D hKb p hp).2
  have hRS := tendstoInMeasure_sum_mul_zero_of_sum_sq (fun n => (p n).count) R S hmR hmS _ hR hS
  have hRV := tendstoInMeasure_sum_mul_zero_of_sum_sq (fun n => (p n).count) R V hmR hmV _ hR hV
  have hSA := tendstoInMeasure_sum_mul_zero_of_sum_sq (fun n => (p n).count) S A hmS hmA _ hS hA
  let E₁ := fun n ω => ∑ k, R n k ω * S n k ω
  let E₂ := fun n ω => ∑ k, R n k ω * V n k ω
  let E₃ := fun n ω => ∑ k, S n k ω * A n k ω
  have hm₁ n : Measurable (E₁ n) := Finset.measurable_sum _ (fun k _ => (hmR n k).mul (hmS n k))
  have hm₂ n : Measurable (E₂ n) := Finset.measurable_sum _ (fun k _ => (hmR n k).mul (hmV n k))
  have hm₃ n : Measurable (E₃ n) := Finset.measurable_sum _ (fun k _ => (hmS n k).mul (hmA n k))
  have h12 : TendstoInMeasure P (fun n ω => E₁ n ω + E₂ n ω) atTop (fun _ => 0) := by
    simpa only [add_zero] using tendstoInMeasure_real_binary E₁ E₂ (fun _ => 0) (fun _ => 0)
      hm₁ hm₂ hRS hRV (fun z => z.1 + z.2) (by fun_prop)
  have h123 : TendstoInMeasure P (fun n ω => (E₁ n ω + E₂ n ω) + E₃ n ω) atTop (fun _ => 0) := by
    simpa only [add_zero] using tendstoInMeasure_real_binary (fun n ω => E₁ n ω + E₂ n ω) E₃
      (fun _ => 0) (fun _ => 0) (fun n => (hm₁ n).add (hm₂ n)) hm₃ h12 hSA
      (fun z => z.1 + z.2) (by fun_prop)
  -- The surviving frozen product has the Brownian covariance contraction.
  have hb : ∀ᵐ ω ∂P, ∀ u, |H u ω * K u ω| ≤ C * D := by
    filter_upwards [hHb, hKb] with ω hb hk u
    rw [abs_mul]
    exact mul_le_mul (hb u) (hk u) (abs_nonneg _) hC
  have hQ := hB.tendsto_weighted_increment_product (fun u ω => H u ω * K u ω)
    (fun u => (hHa u).mul (hKa u)) (hHc.and hKc |>.mono (fun _ h => h.1.mul h.2))
    (C * D) (mul_nonneg hC hD) hb p hp i j
  refine ⟨hQ.1, ?_⟩
  let Q := fun n ω => ∑ k, A n k ω * V n k ω
  have hQ' : TendstoInMeasure P Q atTop
      (fun ω => ∫ u, a i j * (H u ω * K u ω) ∂occupationTimeMeasure T) :=
    hQ.2.congr (fun _ => Eventually.of_forall (fun _ => Finset.sum_congr rfl (fun _ _ => by
      dsimp only [A, V]
      ring))) EventuallyEq.rfl
  have hmQ n : Measurable (Q n) := Finset.measurable_sum _ (fun k _ => (hmA n k).mul (hmV n k))
  have hadd := tendstoInMeasure_real_binary (fun n ω => (E₁ n ω + E₂ n ω) + E₃ n ω) Q
    (fun _ => 0) (fun ω => ∫ u, a i j * (H u ω * K u ω) ∂occupationTimeMeasure T)
    (fun n => ((hm₁ n).add (hm₂ n)).add (hm₃ n)) hmQ h123 hQ' (fun z => z.1 + z.2) (by fun_prop)
  have he n ω : (E₁ n ω + E₂ n ω) + E₃ n ω + Q n ω = ∑ k : Fin (p n).count,
      (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω) *
        (J ((p n).point k.succ) ω - J ((p n).point k.castSucc) ω) := by
    dsimp only [E₁, E₂, E₃, Q]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by dsimp only [R, S]; ring)
  simpa only [he, zero_add] using hadd

/-- Stochastic Riemann sums with continuous adapted coefficients converge
to the integral of the multiplied coefficient whenever that integral is
square integrable. Clipping passes the bounded product-rule calculation
to the full paths in [BI-3.4a], [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.tendsto_weighted_leftEndpointSum {Ω ι : Type*} {mΩ :
  MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ :
    Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace
      ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J H F : Iic T → Ω → ℝ} (hI :
      IsContinuousBrownianIntegral hB i f I) (hJ : IsContinuousBrownianIntegral
    hB i g J) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1,
        hz⟩ z.2) (hg :
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
    g.val z = F ⟨z.1, hz⟩ z.2 * H ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hFa : ∀ u,
      Measurable[ℱ u.val] (F u)) (hHc : ∀ᵐ ω ∂P, Continuous
    (fun u => H u ω)) (hFc : ∀ᵐ ω ∂P, Continuous (fun u => F u ω)) (p : ℕ → TimePartition T) (hp :
      Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count, F ((p n).point k.castSucc) ω * (I ((p
      n).point k.succ) ω - I ((p n).point k.castSucc) ω))
    atTop (J ⟨T, le_rfl⟩) := by
  have : IsProbabilityMeasure P := hB.probability
  let clip := fun (n : ℕ) (x : ℝ) => max (-(n + 1 : ℝ)) (min x (n + 1 : ℝ))
  let Hn := fun n u ω => clip n (H u ω)
  let Fn := fun n u ω => clip n (F u ω)
  have hHna n u : Measurable[ℱ u.val] (Hn n u) :=
      measurable_const.max ((hHa u).min measurable_const)
  have hFna n u : Measurable[ℱ u.val] (Fn n u) :=
      measurable_const.max ((hFa u).min measurable_const)
  have hHnc n : ∀ᵐ ω ∂P, Continuous (fun u => Hn n u ω) :=
    hHc.mono (fun _ hc => continuous_const.max (hc.min continuous_const))
  have hFnc n : ∀ᵐ ω ∂P, Continuous (fun u => Fn n u ω) :=
    hFc.mono (fun _ hc => continuous_const.max (hc.min continuous_const))
  have hHnb n : ∀ᵐ ω ∂P, ∀ u, |Hn n u ω| ≤ (n + 1 : ℝ) :=
    Eventually.of_forall (fun ω u => (abs_symmetric_clip _ _ (by positivity)).1)
  have hFnb n : ∀ᵐ ω ∂P, ∀ u, |Fn n u ω| ≤ (n + 1 : ℝ) :=
    Eventually.of_forall (fun ω u => (abs_symmetric_clip _ _ (by positivity)).1)
  have hPa n u : Measurable[ℱ u.val] (fun ω => Fn n u ω * Hn n u ω) := (hFna n u).mul (hHna n u)
  have hPc n : ∀ᵐ ω ∂P, Continuous (fun u => Fn n u ω * Hn n u ω) :=
    (hFnc n).and (hHnc n) |>.mono (fun _ h => h.1.mul h.2)
  have hPb n : ∀ᵐ ω ∂P, ∀ u, |Fn n u ω * Hn n u ω| ≤ (n + 1 : ℝ) ^ 2 := by
    filter_upwards [hHnb n, hFnb n] with ω hh hfω u
    rw [abs_mul, pow_two]
    exact mul_le_mul (hfω u) (hh u) (abs_nonneg _) (by positivity)
  choose fn In hfn hIn using fun n => exists_integral_of_bounded_continuous_adapted hB i
    (Hn n) (hHna n) (hHnc n) (n + 1 : ℝ) (by positivity) (hHnb n)
  choose gn Jn hgn hJn using fun n => exists_integral_of_bounded_continuous_adapted hB i
    (fun u ω => Fn n u ω * Hn n u ω) (hPa n) (hPc n) ((n + 1 : ℝ) ^ 2) (sq_nonneg _) (hPb n)
  have hlim n := (hIn n).tendsto_weighted_leftEndpointSum_bounded (hJn n) (hfn n) (hgn n)
    (hHna n) (hFna n) (hHnc n) (hFnc n) (n + 1 : ℝ) (n + 1 : ℝ)
    (by positivity) (by positivity) (hHnb n) (hFnb n) p hp
  have hi n := (hI.isLocal hf).pathwise_locality_bounded (hIn n) hHa (hHna n) hHc (hHnc n)
    (n + 1 : ℝ) (by positivity) (hHnb n) (hfn n)
  have hj n := (hJ.isLocal hg).pathwise_locality_bounded (hJn n)
    (fun u => (hFa u).mul (hHa u)) (hPa n) (hFc.and hHc |>.mono (fun _ h => h.1.mul h.2)) (hPc n)
    ((n + 1 : ℝ) ^ 2) (sq_nonneg _) (hPb n) (hgn n)
  obtain ⟨A, _, hcover, hAb⟩ := exists_measurable_path_bound_events (fun u ω => |H u ω| + |F u ω|)
    (fun u => (continuous_abs.measurable.comp ((hHa u).mono (ℱ.le _) le_rfl)).add
      (continuous_abs.measurable.comp ((hFa u).mono (ℱ.le _) le_rfl)))
    (hHc.and hFc |>.mono (fun _ h => h.1.abs.add h.2.abs))
  apply tendstoInMeasure_of_localization A
    (fun n m ω => ∑ k : Fin (p m).count, Fn n ((p m).point k.castSucc) ω *
      (In n ((p m).point k.succ) ω - In n ((p m).point k.castSucc) ω))
    (fun n => Jn n ⟨T, le_rfl⟩) hcover hlim
  intro n
  filter_upwards [hAb, hi n, hj n] with ω ha hiω hjω hn
  have hsum u : |H u ω| + |F u ω| ≤ (n + 1 : ℝ) := by
    have hh := ha n hn u
    have hnonneg := add_nonneg (abs_nonneg (H u ω)) (abs_nonneg (F u ω))
    rwa [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hh
  have hclipH u : Hn n u ω = H u ω := by
    have hb : |H u ω| ≤ (n + 1 : ℝ) := (le_add_of_nonneg_right (abs_nonneg _)).trans (hsum u)
    dsimp only [Hn, clip]
    rw [min_eq_left ((le_abs_self _).trans hb), max_eq_right (by linarith only [neg_abs_le (H u ω),
      hb])]
  have hclipF u : Fn n u ω = F u ω := by
    have hb : |F u ω| ≤ (n + 1 : ℝ) := (le_add_of_nonneg_left (abs_nonneg _)).trans (hsum u)
    dsimp only [Fn, clip]
    rw [min_eq_left ((le_abs_self _).trans hb), max_eq_right (by linarith only [neg_abs_le (F u ω),
      hb])]
  have hiω' := hiω (fun u => (hclipH u).symm)
  have hjω' := hjω (fun u => by
    change F u ω * H u ω = Fn n u ω * Hn n u ω
    rw [hclipH, hclipF])
  refine ⟨fun m => Finset.sum_congr rfl (fun k _ => ?_), hjω' ⟨T, le_rfl⟩⟩
  exact congrArg₂ (fun x y : ℝ => x * y) (hclipF _).symm
    (congrArg₂ (fun x y : ℝ => x - y) (hiω' _) (hiω' _))

/-- Continuous square-integrable Brownian integrals have the coefficient
covariation prescribed by the product rule, without a uniform bound on
their continuous coefficients; [BI-3.4a], [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.tendsto_covariation {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T
    : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB :
      IsBrownianVectorOn ℱ a T B P} {i j : ι} {f g :
    elementaryIntegralDomain ℱ T P} {I J H K : Iic T → Ω → ℝ} (hI : IsContinuousBrownianIntegral hB
      i f I) (hJ : IsContinuousBrownianIntegral hB j g
    J) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2) (hg : ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, g.val z
    = K ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hKa : ∀ u, Measurable[ℱ u.val] (K u))
      (hHc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) (hKc :
    ∀ᵐ ω ∂P, Continuous (fun u => K u ω)) (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p
      n).mesh) atTop (𝓝 0)) : (∀ᵐ ω ∂P, Integrable (fun u =>
    a i j * (H u ω * K u ω)) (occupationTimeMeasure T)) ∧ TendstoInMeasure P (fun n ω => ∑ k : Fin
      (p n).count, (I ((p n).point k.succ) ω - I ((p
    n).point k.castSucc) ω) * (J ((p n).point k.succ) ω - J ((p n).point k.castSucc) ω)) atTop (fun
      ω => ∫ u, a i j * (H u ω * K u ω)
    ∂occupationTimeMeasure T) := by
  have : IsProbabilityMeasure P := hB.probability
  refine ⟨(hHc.and hKc).mono (fun ω hc =>
    ((hc.1.mul hc.2).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace
      _)), ?_⟩
  let clip := fun (n : ℕ) (x : ℝ) => max (-(n + 1 : ℝ)) (min x (n + 1 : ℝ))
  let Hn := fun n u ω => clip n (H u ω)
  let Kn := fun n u ω => clip n (K u ω)
  have hHna n u : Measurable[ℱ u.val] (Hn n u) :=
      measurable_const.max ((hHa u).min measurable_const)
  have hKna n u : Measurable[ℱ u.val] (Kn n u) :=
      measurable_const.max ((hKa u).min measurable_const)
  have hHnc n : ∀ᵐ ω ∂P, Continuous (fun u => Hn n u ω) :=
    hHc.mono (fun _ hc => continuous_const.max (hc.min continuous_const))
  have hKnc n : ∀ᵐ ω ∂P, Continuous (fun u => Kn n u ω) :=
    hKc.mono (fun _ hc => continuous_const.max (hc.min continuous_const))
  have hHnb n : ∀ᵐ ω ∂P, ∀ u, |Hn n u ω| ≤ (n + 1 : ℝ) :=
    Eventually.of_forall (fun ω u => (abs_symmetric_clip _ _ (by positivity)).1)
  have hKnb n : ∀ᵐ ω ∂P, ∀ u, |Kn n u ω| ≤ (n + 1 : ℝ) :=
    Eventually.of_forall (fun ω u => (abs_symmetric_clip _ _ (by positivity)).1)
  choose fn In hfn hIn using fun n => exists_integral_of_bounded_continuous_adapted hB i
    (Hn n) (hHna n) (hHnc n) (n + 1 : ℝ) (by positivity) (hHnb n)
  choose gn Jn hgn hJn using fun n => exists_integral_of_bounded_continuous_adapted hB j
    (Kn n) (hKna n) (hKnc n) (n + 1 : ℝ) (by positivity) (hKnb n)
  have hlim n := ((hIn n).tendsto_covariation_bounded (hJn n) (hfn n) (hgn n)
    (hHna n) (hKna n) (hHnc n) (hKnc n) (n + 1 : ℝ) (n + 1 : ℝ)
    (by positivity) (by positivity) (hHnb n) (hKnb n) p hp).2
  have hi n := (hI.isLocal hf).pathwise_locality_bounded (hIn n) hHa (hHna n) hHc (hHnc n)
    (n + 1 : ℝ) (by positivity) (hHnb n) (hfn n)
  have hj n := (hJ.isLocal hg).pathwise_locality_bounded (hJn n) hKa (hKna n) hKc (hKnc n)
    (n + 1 : ℝ) (by positivity) (hKnb n) (hgn n)
  obtain ⟨A, _, hcover, hAb⟩ := exists_measurable_path_bound_events (fun u ω => |H u ω| + |K u ω|)
    (fun u => (continuous_abs.measurable.comp ((hHa u).mono (ℱ.le _) le_rfl)).add
      (continuous_abs.measurable.comp ((hKa u).mono (ℱ.le _) le_rfl)))
    (hHc.and hKc |>.mono (fun _ h => h.1.abs.add h.2.abs))
  apply tendstoInMeasure_of_localization A
    (fun n m ω => ∑ k : Fin (p m).count,
      (In n ((p m).point k.succ) ω - In n ((p m).point k.castSucc) ω) *
        (Jn n ((p m).point k.succ) ω - Jn n ((p m).point k.castSucc) ω))
    (fun n ω => ∫ u, a i j * (Hn n u ω * Kn n u ω) ∂occupationTimeMeasure T) hcover hlim
  intro n
  filter_upwards [hAb, hi n, hj n] with ω ha hiω hjω hn
  have hb u : |H u ω| + |K u ω| ≤ (n + 1 : ℝ) := by
    have hh := ha n hn u
    rwa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (H u ω)) (abs_nonneg (K u ω)))] at
      hh
  have he x (hx : |x| ≤ (n + 1 : ℝ)) : clip n x = x := by
    dsimp only [clip]
    rw [min_eq_left ((le_abs_self _).trans hx), max_eq_right (by linarith only [neg_abs_le x, hx])]
  have hHn u : Hn n u ω = H u ω := he _ ((le_add_of_nonneg_right (abs_nonneg _)).trans (hb u))
  have hKn u : Kn n u ω = K u ω := he _ ((le_add_of_nonneg_left (abs_nonneg _)).trans (hb u))
  have hiω' := hiω (fun u => (hHn u).symm)
  have hjω' := hjω (fun u => (hKn u).symm)
  refine ⟨fun m => Finset.sum_congr rfl (fun k _ => ?_), ?_⟩
  · exact congrArg₂ (fun x y : ℝ => x * y)
      (congrArg₂ (fun x y : ℝ => x - y) (hiω' _) (hiω' _))
      (congrArg₂ (fun x y : ℝ => x - y) (hjω' _) (hjω' _))
  · apply integral_congr_ae
    exact Eventually.of_forall (fun u => congrArg (fun x : ℝ => a i j * x)
      (congrArg₂ (fun x y : ℝ => x * y) (hHn u) (hKn u)).symm)

/-- Left stochastic-product sums against an ordinary integrable drift
converge to the corresponding time integral; [BI-3.4a], [BI-4.5]. -/
theorem TimePartition.tendsto_weighted_cumulative {T : ℝ≥0} (p : ℕ → TimePartition T) (hp : Tendsto
  (fun n => (p n).mesh) atTop (𝓝 0)) (F D : Iic T →
    ℝ) (hF : Continuous F) (hD : Integrable D (occupationTimeMeasure T)) : Integrable (fun u => F u
      * D u) (occupationTimeMeasure T) ∧ Tendsto (fun n
    => ∑ k : Fin (p n).count, F ((p n).point k.castSucc) * ((∫ u in Iic ((p n).point k.succ),
      D u ∂occupationTimeMeasure T) - ∫ u in Iic ((p n).point
    k.castSucc), D u ∂occupationTimeMeasure T)) atTop (𝓝 (∫ u, F u * D u ∂occupationTimeMeasure T))
      := by
  let A := fun u => ∫ v in Iic u, D v ∂occupationTimeMeasure T
  have hc := continuous_time_cumulative_of_integrable D hD
  have hv := boundedVariation_time_cumulative_of_integrable D hD
  let L := fun u => ContinuousLinearMap.mul ℝ ℝ (F u)
  have hL : Continuous L := (ContinuousLinearMap.mul ℝ ℝ).continuous.comp hF
  have hs := TimePartition.tendsto_stieltjesSum p hp A hc hv L hL
  have he := (stieltjes_time_cumulative D hD hv L hL).2
  obtain ⟨C, _, hC⟩ := (isCompact_range hF).isBounded.exists_pos_norm_le
  have hint : Integrable (fun u => F u * D u) (occupationTimeMeasure T) :=
    hD.bdd_mul hF.aestronglyMeasurable (Eventually.of_forall (fun u => hC _ ⟨u, rfl⟩))
  refine ⟨hint, ?_⟩
  rw [he] at hs
  exact hs.2


/-- The product rule for a continuous Brownian-integral process and a
continuous Itô process with ordinary drift. The covariance contraction
and the two stochastic product coefficients are those of [BI-3.4a],
applied to the density and exponential in [BI-4.5]. -/
theorem ito_density_product_terminal {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq
  ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure
    Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ a T B P)
      (M Y : Iic T → Ω → ℝ) (hMa : ∀ u, Measurable[ℱ u.val]
    (M u)) (hYa : ∀ u, Measurable[ℱ u.val] (Y u)) (hMc : ∀ᵐ ω ∂P, Continuous (fun u => M u ω))
        (H K :
      ι → Iic T → Ω → ℝ) (hHa : ∀ i u, Measurable[ℱ u.val]
    (H i u)) (hKa : ∀ i u, Measurable[ℱ u.val] (K i u)) (hHc : ∀ i, ∀ᵐ ω ∂P, Continuous
        (fun u => H i
      u ω)) (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun u => K
    i u ω)) (f g r q : ι → elementaryIntegralDomain ℱ T P) (I J U V : ι → Iic T → Ω → ℝ) (hI : ∀ i,
      IsContinuousBrownianIntegral hB i (f i) (I i)) (hJ
    : ∀ j, IsContinuousBrownianIntegral hB j (g j) (J j)) (hU : ∀ i, IsContinuousBrownianIntegral hB
      i (r i) (U i)) (hV : ∀ j,
    IsContinuousBrownianIntegral hB j (q j) (V j)) (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P,
      ∀ hz : z.1 ≤ T, (f i).val z = H i ⟨z.1, hz⟩ z.2) (hg : ∀
    j, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (g j).val z = K j ⟨z.1, hz⟩ z.2) (hr : ∀ i,
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
    (r i).val z = Y ⟨z.1, hz⟩ z.2 * H i ⟨z.1, hz⟩ z.2) (hq : ∀ j, ∀ᵐ z ∂timeProbabilityMeasure T P,
      ∀ hz : z.1 ≤ T, (q j).val z = M ⟨z.1, hz⟩ z.2 * K j
    ⟨z.1, hz⟩ z.2) (hYc : ∀ᵐ ω ∂P, Continuous (fun u => Y u ω)) (D : Iic T → Ω → ℝ) (hMe : ∀ᵐ ω ∂P,
      ∀ s t : Iic T, s ≤ t → M t ω - M s ω = ∑ i, (I i t
    ω - I i s ω)) (hYe : ∀ᵐ ω ∂P, Integrable (fun u => D u ω) (occupationTimeMeasure T) ∧ ∀ s t :
      Iic T, s ≤ t → Y t ω - Y s ω = (∑ j, (J j t ω - J j
    s ω)) + ∫ u in Ioc s t, D u ω ∂occupationTimeMeasure T) : ∀ᵐ ω ∂P, Integrable (fun u => M u ω *
      D u ω) (occupationTimeMeasure T) ∧ (∀ i j,
    Integrable (fun u => a i j * (H i u ω * K j u ω)) (occupationTimeMeasure T)) ∧ M ⟨T, le_rfl⟩ ω *
      Y ⟨T, le_rfl⟩ ω - M ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω =
    (∑ i, U i ⟨T, le_rfl⟩ ω) + (∑ j, V j ⟨T, le_rfl⟩ ω) + (∫ u, M u ω * D u ω ∂occupationTimeMeasure
      T) + ∑ i, ∑ j, ∫ u, a i j * (H i u ω * K j u ω)
    ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let p := TimePartition.uniform T
  have hp := TimePartition.tendsto_mesh_uniform T
  have hmM u : Measurable (M u) := (hMa u).mono (ℱ.le _) le_rfl
  have hmY u : Measurable (Y u) := (hYa u).mono (ℱ.le _) le_rfl
  have hmI i u : Measurable (I i u) := ((hI i).1 u).mono (ℱ.le _) le_rfl
  have hmJ j u : Measurable (J j u) := ((hJ j).1 u).mono (ℱ.le _) le_rfl
  let A := fun u ω => Y u ω - ∑ j, J j u ω
  have hmA u : Measurable (A u) := (hmY u).sub (Finset.measurable_sum _ (fun j _ => hmJ j u))
  let Γ := fun n ω => ∑ k : Fin (p n).count, M ((p n).point k.castSucc) ω *
    (A ((p n).point k.succ) ω - A ((p n).point k.castSucc) ω)
  let Ξ := fun n ω => ∑ k : Fin (p n).count,
    (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω) *
      (A ((p n).point k.succ) ω - A ((p n).point k.castSucc) ω)
  have hmΓ n : Measurable (Γ n) := Finset.measurable_sum _ (fun _ _ => (hmM _).mul ((hmA _).sub (hmA
    _)))
  have hmΞ n : Measurable (Ξ n) := Finset.measurable_sum _ (fun _ _ => ((hmM _).sub (hmM _)).mul
    ((hmA _).sub (hmA _)))
  -- Identify the finite-variation part and its two deterministic limits.
  have hAinc : ∀ᵐ ω ∂P, Integrable (fun u => D u ω) (occupationTimeMeasure T) ∧
      ∀ s t : Iic T, s ≤ t → A t ω - A s ω =
        (∫ u in Iic t, D u ω ∂occupationTimeMeasure T) - ∫ u in Iic s, D u ω ∂occupationTimeMeasure
          T := by
    filter_upwards [hYe] with ω hy
    refine ⟨hy.1, ?_⟩
    intro s t hst
    have hi : (∫ u in Iic t, D u ω ∂occupationTimeMeasure T) - ∫ u in Iic s,
      D u ω ∂occupationTimeMeasure T =
        ∫ u in Ioc s t, D u ω ∂occupationTimeMeasure T := by
      rw [← setIntegral_sdiff measurableSet_Iic hy.1.integrableOn (Iic_subset_Iic.mpr hst),
        Iic_sdiff_Iic]
    have he := hy.2 s t hst
    dsimp only [A]
    rw [Finset.sum_sub_distrib] at he
    linarith only [hi, he]
  have hΓpath : ∀ᵐ ω ∂P, Integrable (fun u => M u ω * D u ω) (occupationTimeMeasure T) ∧
      Tendsto (fun n => Γ n ω) atTop (𝓝 (∫ u, M u ω * D u ω ∂occupationTimeMeasure T)) := by
    filter_upwards [hMc, hAinc] with ω hc ha
    have ht := TimePartition.tendsto_weighted_cumulative p hp (fun u => M u ω) (fun u => D u ω) hc
      ha.1
    refine ⟨ht.1, ht.2.congr' (Eventually.of_forall (fun n => ?_))⟩
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun x : ℝ => M ((p n).point k.castSucc) ω * x)
      (ha.2 _ _ ((p n).monotone_point (Fin.castSucc_le_succ k))).symm)
  have hΞpath : ∀ᵐ ω ∂P, Tendsto (fun n => Ξ n ω) atTop (𝓝 0) := by
    filter_upwards [hMc, hAinc] with ω hc ha
    have ht := TimePartition.tendsto_cross_finiteVariation p hp (fun u => M u ω)
      (fun u => ∫ v in Iic u, D v ω ∂occupationTimeMeasure T) hc
      (boundedVariation_time_cumulative_of_integrable _ ha.1)
    refine ht.congr' (Eventually.of_forall (fun n => ?_))
    exact Finset.sum_congr rfl (fun k _ => congrArg (fun x : ℝ =>
      (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω) * x)
      (ha.2 _ _ ((p n).monotone_point (Fin.castSucc_le_succ k))).symm)
  have hΓ := tendstoInMeasure_of_tendsto_ae (fun n => (hmΓ n).aestronglyMeasurable) (hΓpath.mono
    (fun _ h => h.2))
  have hΞ := tendstoInMeasure_of_tendsto_ae (fun n => (hmΞ n).aestronglyMeasurable) hΞpath
  let L := fun i n ω => ∑ k : Fin (p n).count, Y ((p n).point k.castSucc) ω *
    (I i ((p n).point k.succ) ω - I i ((p n).point k.castSucc) ω)
  let R := fun j n ω => ∑ k : Fin (p n).count, M ((p n).point k.castSucc) ω *
    (J j ((p n).point k.succ) ω - J j ((p n).point k.castSucc) ω)
  let C := fun i j n ω => ∑ k : Fin (p n).count,
    (I i ((p n).point k.succ) ω - I i ((p n).point k.castSucc) ω) *
      (J j ((p n).point k.succ) ω - J j ((p n).point k.castSucc) ω)
  have hmL i n : Measurable (L i n) := Finset.measurable_sum _ (fun _ _ => (hmY _).mul ((hmI i
    _).sub (hmI i _)))
  have hmR j n : Measurable (R j n) := Finset.measurable_sum _ (fun _ _ => (hmM _).mul ((hmJ j
    _).sub (hmJ j _)))
  have hmC i j n : Measurable (C i j n) := Finset.measurable_sum _ (fun _ _ => ((hmI i _).sub (hmI i
    _)).mul ((hmJ j _).sub (hmJ j _)))
  -- The stochastic product coefficients give the two left-sum limits.
  have hL i := (hI i).tendsto_weighted_leftEndpointSum (hU i) (hf i) (hr i) (hHa i) hYa (hHc i) hYc
    p hp
  have hR j := (hJ j).tendsto_weighted_leftEndpointSum (hV j) (hg j) (hq j) (hKa j) hMa (hKc j) hMc
    p hp
  have hLs := tendstoInMeasure_real_sum L (fun i => U i ⟨T, le_rfl⟩) hmL hL
  have hRs := tendstoInMeasure_real_sum R (fun j => V j ⟨T, le_rfl⟩) hmR hR
  have hRΓ := tendstoInMeasure_real_binary (fun n ω => ∑ j, R j n ω) Γ
    (fun ω => ∑ j, V j ⟨T, le_rfl⟩ ω) (fun ω => ∫ u, M u ω * D u ω ∂occupationTimeMeasure T)
    (fun n => Finset.measurable_sum _ (fun j _ => hmR j n)) hmΓ hRs hΓ (fun z => z.1 + z.2) (by
      fun_prop)
  -- The cross-increment limit is the covariance contraction; finite variation contributes zero.
  have hc i j := (hI i).tendsto_covariation (hJ j) (hf i) (hg j) (hHa i) (hKa j) (hHc i) (hKc j) p
    hp
  have hCs := tendstoInMeasure_real_sum (fun i n ω => ∑ j, C i j n ω)
    (fun i ω => ∑ j, ∫ u, a i j * (H i u ω * K j u ω) ∂occupationTimeMeasure T)
    (fun i n => Finset.measurable_sum _ (fun j _ => hmC i j n))
    (fun i => tendstoInMeasure_real_sum (C i) _ (hmC i) (fun j => (hc i j).2))
  have hCΞ := tendstoInMeasure_real_binary (fun n ω => ∑ i, ∑ j, C i j n ω) Ξ
    (fun ω => ∑ i, ∑ j, ∫ u, a i j * (H i u ω * K j u ω) ∂occupationTimeMeasure T) (fun _ => 0)
    (fun n => Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hmC i j n)))
      hmΞ
    hCs hΞ (fun z => z.1 + z.2) (by fun_prop)
  have hDY s t ω : Y t ω - Y s ω = (∑ j, (J j t ω - J j s ω)) + (A t ω - A s ω) := by
    dsimp only [A]
    rw [Finset.sum_sub_distrib]
    ring
  have hUlim : TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      M ((p n).point k.castSucc) ω * (Y ((p n).point k.succ) ω - Y ((p n).point k.castSucc) ω))
        atTop
      (fun ω => (∑ j, V j ⟨T, le_rfl⟩ ω) + ∫ u, M u ω * D u ω ∂occupationTimeMeasure T) := by
    apply hRΓ.congr _ EventuallyEq.rfl
    intro n
    exact Eventually.of_forall (fun ω => by
      dsimp only [R, Γ]
      rw [← Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hDY, mul_add, Finset.mul_sum])
  have hVlim : TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      Y ((p n).point k.castSucc) ω * (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω))
        atTop
      (fun ω => ∑ i, U i ⟨T, le_rfl⟩ ω) := by
    apply hLs.congr _ EventuallyEq.rfl
    intro n
    filter_upwards [hMe] with ω hm
    dsimp only [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [hm _ _ ((p n).monotone_point (Fin.castSucc_le_succ k)), Finset.mul_sum]
  have hWlim : TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      (M ((p n).point k.succ) ω - M ((p n).point k.castSucc) ω) *
        (Y ((p n).point k.succ) ω - Y ((p n).point k.castSucc) ω)) atTop
      (fun ω => ∑ i, ∑ j, ∫ u, a i j * (H i u ω * K j u ω) ∂occupationTimeMeasure T) := by
    have hh : TendstoInMeasure P (fun n ω => (∑ i, ∑ j, C i j n ω) + Ξ n ω) atTop
        (fun ω => ∑ i, ∑ j, ∫ u, a i j * (H i u ω * K j u ω) ∂occupationTimeMeasure T) := by
      simpa only [add_zero] using hCΞ
    apply hh.congr _ EventuallyEq.rfl
    intro n
    filter_upwards [hMe] with ω hm
    dsimp only [C, Ξ]
    let W := fun i j (k : Fin (p n).count) =>
      (I i ((p n).point k.succ) ω - I i ((p n).point k.castSucc) ω) *
        (J j ((p n).point k.succ) ω - J j ((p n).point k.castSucc) ω)
    have hperm : (∑ i, ∑ j, ∑ k, W i j k) = ∑ k, ∑ i, ∑ j, W i j k := by
      calc
        _ = ∑ i, ∑ k, ∑ j, W i j k := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hperm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hDY, mul_add]
    congr 1
    rw [hm _ _ ((p n).monotone_point (Fin.castSucc_le_succ k)), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
  have he := TimePartition.product_identity_of_limits p M Y hmM hmY _ _ _ hUlim hVlim hWlim
  filter_upwards [he, hΓpath, ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => (hc i j).1))]
    with ω heω hmd hcov
  exact ⟨hmd.1, hcov, by linarith only [heω]⟩

/-- Restriction to a shorter horizon preserves the specified continuous
representative of a stochastic coefficient; [BI-3.4a]. -/
theorem restrict_integral_input_representation {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} (u : Iic T) (f : elementaryIntegralDomain ℱ T P) (H : Iic T → Ω → ℝ) (hf : ∀ᵐ z
      ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H
    ⟨z.1, hz⟩ z.2) : ∀ᵐ z ∂timeProbabilityMeasure u.val P, ∀ hz : z.1 ≤ u.val,
      (restrictClosedElementaryDomain u f).val z = H ⟨z.1, hz.trans u.property⟩ z.2 := by
  filter_upwards [restrictElementaryDomain_ae u f, ae_mono (timeProbabilityMeasure_mono (P := P)
    u.property) hf]
    with z hz hfz hzu
  exact hz.trans (hfz (hzu.trans u.property))

/-- Restricted ordinary drift integrals agree on their actual compact
carriers, including endpoints; [BI-3.4a], [BI-4.5]. -/
theorem setIntegral_restrictHorizon
    {T : ℝ≥0} (u : Iic T) (F : Iic T → ℝ) (hF : Continuous F) (s t : Iic u.val) :
    let inc := fun v : Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Iic T)
    IntegrableOn (fun v => F (inc v)) (Ioc s t) (occupationTimeMeasure u.val) ∧
      (∫ v in Ioc s t, F (inc v) ∂occupationTimeMeasure u.val) =
        ∫ v in Ioc (inc s) (inc t), F v ∂occupationTimeMeasure T := by
  let inc := fun v : Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hinj : Function.Injective inc :=
      fun v w h => Subtype.ext (congrArg (fun t : Iic T => t.val) h)
  have he := (hi.isClosedEmbedding hinj).measurableEmbedding.integral_map
    (μ := occupationTimeMeasure u.val) ((Ioc (inc s) (inc t)).indicator F)
  rw [occupationTimeMeasure_restrictHorizon_map u] at he
  refine ⟨(hF.comp hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hs : Ioc (inc s) (inc t) ∩ Iic u = Ioc (inc s) (inc t) :=
    inter_eq_left.mpr (fun _ hv => hv.2.trans (show inc t ≤ u from t.property))
  calc
    _ = ∫ v : Iic u.val, (Ioc (inc s) (inc t)).indicator F (inc v) ∂occupationTimeMeasure
        u.val := by
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall (fun _ => rfl))
    _ = _ := he.symm.trans (by rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc, hs])

/-- The product rule and zero total drift give the stochastic representation
of the density product at every endpoint; [BI-4.5]. -/
theorem density_product_representation_of_ito {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P
    : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ
      a T B P) (M Y : Iic T → Ω → ℝ) (hMa : ∀ u,
    Measurable[ℱ u.val] (M u)) (hYa : ∀ u, Measurable[ℱ u.val] (Y u)) (hMc : ∀ᵐ ω ∂P, Continuous
        (fun u
      => M u ω)) (H K : ι → Iic T → Ω → ℝ) (hHa : ∀ i u,
    Measurable[ℱ u.val] (H i u)) (hKa : ∀ i u, Measurable[ℱ u.val] (K i u)) (hHc : ∀ i, ∀ᵐ ω ∂P,
      Continuous (fun u => H i u ω)) (hKc : ∀ i, ∀ᵐ ω ∂P,
    Continuous (fun u => K i u ω)) (f g r q : ι → elementaryIntegralDomain ℱ T P) (I J U V : ι → Iic
      T → Ω → ℝ) (hI : ∀ i,
    IsContinuousBrownianIntegral hB i (f i) (I i)) (hJ : ∀ j, IsContinuousBrownianIntegral hB j (g
      j) (J j)) (hU : ∀ i, IsContinuousBrownianIntegral
    hB i (r i) (U i)) (hV : ∀ j, IsContinuousBrownianIntegral hB j (q j) (V j)) (hf : ∀ i,
      ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (f i).val z
    = H i ⟨z.1, hz⟩ z.2) (hg : ∀ j, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (g j).val z
      = K j ⟨z.1, hz⟩ z.2) (hr : ∀ i, ∀ᵐ z
    ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, (r i).val z = Y ⟨z.1, hz⟩ z.2 * H i ⟨z.1,
      hz⟩ z.2) (hq : ∀ j, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz :
    z.1 ≤ T, (q j).val z = M ⟨z.1, hz⟩ z.2 * K j ⟨z.1, hz⟩ z.2) (hYc : ∀ᵐ ω ∂P, Continuous (fun u
      => Y u ω)) (D : Iic T → Ω → ℝ) (hMe : ∀ᵐ ω ∂P, ∀ s t :
    Iic T, s ≤ t → M t ω - M s ω = ∑ i, (I i t ω - I i s ω)) (hYe : ∀ᵐ ω ∂P, Integrable (fun u
      => D u ω) (occupationTimeMeasure T) ∧ ∀ s t : Iic T, s
    ≤ t → Y t ω - Y s ω = (∑ j, (J j t ω - J j s ω)) + ∫ u in Ioc s t, D u ω ∂occupationTimeMeasure
      T) (hDc : ∀ᵐ ω ∂P, Continuous (fun u => D u ω))
    (hcancel : ∀ᵐ ω ∂P, ∀ u, M u ω * D u ω + ∑ i, ∑ j, a i j * (H i u ω * K j u ω) = 0) : ∀ u,
      (fun ω => M u ω * Y u ω) =ᵐ[P] fun ω => M ⟨0, T.val_nonneg⟩ ω *
    Y ⟨0, T.val_nonneg⟩ ω + (∑ i, U i u ω) + ∑ j, V j u ω := by
  have : IsProbabilityMeasure P := hB.probability
  intro u
  let inc := fun v : Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hY' : ∀ᵐ ω ∂P, Integrable (fun v => D (inc v) ω) (occupationTimeMeasure u.val) ∧
      ∀ s t : Iic u.val, s ≤ t → Y (inc t) ω - Y (inc s) ω =
        (∑ j, (J j (inc t) ω - J j (inc s) ω)) + ∫ v in Ioc s t, D (inc v) ω ∂occupationTimeMeasure
          u.val := by
    filter_upwards [hYe, hDc] with ω hy hc
    refine ⟨(hc.comp hi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    intro s t hst
    have hh := hy.2 (inc s) (inc t) hst
    rw [← (setIntegral_restrictHorizon u (fun v => D v ω) hc s t).2] at hh
    exact hh
  have ht := ito_density_product_terminal (hB.restrict_provider u.property)
    (fun v => M (inc v)) (fun v => Y (inc v)) (fun v => hMa (inc v)) (fun v => hYa (inc v))
    (hMc.mono (fun _ hc => hc.comp hi))
    (fun i v => H i (inc v)) (fun j v => K j (inc v)) (fun i v => hHa i (inc v)) (fun j v => hKa j
      (inc v))
    (fun i => (hHc i).mono (fun _ hc => hc.comp hi)) (fun j => (hKc j).mono (fun _ hc => hc.comp
      hi))
    (fun i => restrictClosedElementaryDomain u (f i)) (fun j => restrictClosedElementaryDomain u (g
      j))
    (fun i => restrictClosedElementaryDomain u (r i)) (fun j => restrictClosedElementaryDomain u (q
      j))
    (fun i v => I i (inc v)) (fun j v => J j (inc v)) (fun i v => U i (inc v)) (fun j v => V j (inc
      v))
    (fun i => (hI i).restrictHorizon u) (fun j => (hJ j).restrictHorizon u)
    (fun i => (hU i).restrictHorizon u) (fun j => (hV j).restrictHorizon u)
    (fun i => restrict_integral_input_representation u (f i) (H i) (hf i))
    (fun j => restrict_integral_input_representation u (g j) (K j) (hg j))
    (fun i => restrict_integral_input_representation u (r i) (fun v ω => Y v ω * H i v ω) (hr i))
    (fun j => restrict_integral_input_representation u (q j) (fun v ω => M v ω * K j v ω) (hq j))
    (hYc.mono (fun _ hc => hc.comp hi)) (fun v => D (inc v))
    (hMe.mono (fun ω hm s t hst => hm (inc s) (inc t) hst)) hY'
  filter_upwards [ht, hcancel] with ω htω hc
  have hCov : Integrable (fun v : Iic u.val => ∑ i, ∑ j,
      a i j * (H i (inc v) ω * K j (inc v) ω)) (occupationTimeMeasure u.val) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => htω.2.1 i j))
  have hz : (∫ v, M (inc v) ω * D (inc v) ω ∂occupationTimeMeasure u.val) +
      (∑ i, ∑ j, ∫ v, a i j * (H i (inc v) ω * K j (inc v) ω) ∂occupationTimeMeasure u.val) =
          0 := by
    calc
      _ = ∫ v, M (inc v) ω * D (inc v) ω + ∑ i, ∑ j,
          a i j * (H i (inc v) ω * K j (inc v) ω) ∂occupationTimeMeasure u.val := by
        rw [integral_add htω.1 hCov, integral_finsetSum _ (fun i _ =>
          integrable_finsetSum _ (fun j _ => htω.2.1 i j))]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => htω.2.1 i j)).symm)
      _ = 0 := integral_eq_zero_of_ae (Eventually.of_forall (fun v => hc (inc v)))
  have hh := htω.2.2
  change M u ω * Y u ω - M ⟨0, T.val_nonneg⟩ ω * Y ⟨0, T.val_nonneg⟩ ω = _ at hh
  linarith only [hh, hz]

end PathLaws
end
