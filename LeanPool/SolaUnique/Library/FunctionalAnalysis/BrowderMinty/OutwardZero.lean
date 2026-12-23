/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Outward pairing gives a zero

A field on a finite-dimensional real inner product space, continuous on the closed ball of
radius `R > 0` and pointing strictly outward on its sphere, vanishes somewhere in the ball
`PLaplace.exists_zero_of_outward_pairing`.

The proof goes through Brouwer's fixed-point theorem for the closed unit ball
`PLaplace.B1_exists_fixedPoint`, proved through the following analytic steps:

* `PLaplace.B1_integral_det_eq`: if `g` is Lipschitz, vanishes off the open unit ball and is
  differentiable there with continuous derivative, then `∫_{B} det (1 + Dg) = |B|`. For small
  `t ≥ 0` the map `x ↦ x + t g x` is a bijection of the ball (Banach's fixed-point theorem), so
  the change of variables formula gives `∫_{B} det (1 + t Dg) = |B|`; the left side is a
  polynomial in `t`, hence constant.
* `PLaplace.B1_exists_fixedPoint_of_contDiff`: a `C¹` self-map of the ball without fixed point
  yields a `C¹` retraction `r` onto the sphere (the ray from `f x` through `x`), whose Jacobian
  vanishes in the ball; this contradicts the previous identity for `g = r - id`.
* `PLaplace.B1_exists_fixedPoint`: continuous maps, by smooth approximation.
-/

public section

namespace PLaplace

section Helpers

open MeasureTheory Metric Set Filter Topology
open scoped NNReal

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `t ↦ det (1 + t A)` is a polynomial in `t` whose coefficients depend continuously on `A`. -/
theorem B1_det_expansion :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (c : ι → (E →L[ℝ] E) → ℝ),
      (∀ i, Continuous (c i)) ∧
      ∀ (t : ℝ) (A : E →L[ℝ] E),
        (ContinuousLinearMap.id ℝ E + t • A).det = ∑ i, t ^ k i * c i A := by
  classical
  set n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let M : (E →L[ℝ] E) → Matrix (Fin n) (Fin n) ℝ := fun A =>
    LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  have hM : ∀ i j, Continuous fun A : E →L[ℝ] E => M A j i := by
    intro i j
    have : (fun A : E →L[ℝ] E => M A j i) = fun A => b.equivFunL (A (b i)) j := by
      funext A
      simp [M, LinearMap.toMatrix_apply]
    rw [this]
    exact (continuous_apply j).comp (b.equivFunL.continuous.comp (continuous_eval_const (b i)))
  refine ⟨Equiv.Perm (Fin n) × Finset (Fin n), inferInstance, fun p => p.2.card,
    fun p A => ((Equiv.Perm.sign p.1 : ℤ) : ℝ) *
      ((∏ i ∈ p.2, M A (p.1 i) i) *
        ∏ i ∈ Finset.univ \ p.2, (1 : Matrix (Fin n) (Fin n) ℝ) (p.1 i) i),
    ?_, ?_⟩
  · intro p
    refine continuous_const.mul (Continuous.mul ?_ continuous_const)
    exact continuous_finsetProd _ fun i _ => hM i (p.1 i)
  · intro t A
    have hmat : LinearMap.toMatrix b b
        ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 + t • M A := by
      simp [M, map_add, map_smul]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat, Matrix.det_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : ∏ i, (1 + t • M A) (σ i) i =
        ∏ i, (t * M A (σ i) i + (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [add_comm]
    rw [hprod, Finset.prod_add, Finset.powerset_univ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Units.smul_def, zsmul_eq_mul]
    ring

omit [FiniteDimensional ℝ E] in
/-- `det (1 + t A) > 0` when `‖t A‖ < 1`. -/
theorem B1_det_pos {A : E →L[ℝ] E} {L t : ℝ} (hA : ‖A‖ ≤ L) (ht : 0 ≤ t) (htL : t * L < 1) :
    0 < (ContinuousLinearMap.id ℝ E + t • A).det := by
  set F : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • A).det with hF
  have hFc : Continuous F :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ s ∈ Icc (0 : ℝ) t, F s ≠ 0 := by
    intro s hs hzero
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero hzero
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    rw [LinearMap.mem_ker] at hv
    have hv' : v + s • A v = 0 := by simpa using hv
    have h1 : ‖v‖ ≤ s * L * ‖v‖ := by
      have : v = -(s • A v) := eq_neg_of_add_eq_zero_left hv'
      calc ‖v‖ = ‖-(s • A v)‖ := congrArg norm this
        _ = ‖s • A v‖ := norm_neg _
        _ = s * ‖A v‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
        _ ≤ s * (L * ‖v‖) := by
          gcongr
          · exact hs.1
          · exact (A.le_opNorm v).trans (by gcongr)
        _ = s * L * ‖v‖ := by ring
    have hsL : s * L < 1 := by
      have hL : 0 ≤ L := (norm_nonneg _).trans hA
      calc s * L ≤ t * L := by gcongr; exact hs.2
        _ < 1 := htL
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    nlinarith
  by_contra hle
  replace hle : F t ≤ 0 := not_lt.mp hle
  have hF0 : F 0 = 1 := by
    simp only [hF, zero_smul, add_zero]
    change LinearMap.det ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
  have hmem : (0 : ℝ) ∈ Icc (F t) (F 0) := ⟨hle, by rw [hF0]; exact zero_le_one⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hFc.continuousOn hmem
  exact hne s hs hs0

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The volume identity behind the no-retraction theorem: if `g` is Lipschitz, vanishes off the
open unit ball and has a continuous derivative `g'` in it, then `∫_{B} det (1 + g') = |B|`. -/
theorem B1_integral_det_eq {g : E → E} {g' : E → E →L[ℝ] E} {L : ℝ≥0} (hlip : LipschitzWith L g)
    (hzero : ∀ x, 1 ≤ ‖x‖ → g x = 0) (hderiv : ∀ x ∈ ball (0 : E) 1, HasFDerivAt g (g' x) x)
    (hcont : ContinuousOn g' (ball (0 : E) 1)) :
    ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + g' x).det ∂μ =
      μ.real (ball (0 : E) 1) := by
  obtain ⟨ι, _, k, c, hc, hexp⟩ := B1_det_expansion (E := E)
  have hbd : ∀ x ∈ ball (0 : E) 1, ‖g' x‖ ≤ L := fun x hx => (hderiv x hx).le_of_lipschitz hlip
  have hint : ∀ i, IntegrableOn (fun x => c i (g' x)) (ball (0 : E) 1) μ := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) L).exists_bound_of_continuousOn
      (hc i).continuousOn
    refine IntegrableOn.of_bound measure_ball_lt_top
      (((hc i).comp_continuousOn hcont).aestronglyMeasurable measurableSet_ball) C ?_
    rw [ae_restrict_iff' measurableSet_ball]
    refine Eventually.of_forall fun x hx => hC _ ?_
    simpa using hbd x hx
  set P : Polynomial ℝ := ∑ i, Polynomial.C (∫ x in ball (0 : E) 1, c i (g' x) ∂μ) *
    Polynomial.X ^ k i with hPdef
  have hP : ∀ t : ℝ, ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • g' x).det ∂μ =
      P.eval t := by
    intro t
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _), hPdef,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  set t₀ : ℝ := 1 / (2 * ((L : ℝ) + 1)) with ht₀
  have ht₀pos : 0 < t₀ := by positivity
  have hsmall : ∀ t ∈ Icc (0 : ℝ) t₀, P.eval t = μ.real (ball (0 : E) 1) := by
    intro t ht
    have htL : t * L < 1 := by
      have h1 : t * L ≤ t₀ * L := by gcongr; exact ht.2
      have h2 : t₀ * L < 1 := by
        rw [ht₀, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith [NNReal.coe_nonneg L]
      linarith
    set φ : E → E := fun x => x + t • g x with hφ
    have hφ' : ∀ x ∈ ball (0 : E) 1,
        HasFDerivAt φ (ContinuousLinearMap.id ℝ E + t • g' x) x := fun x hx =>
      (hasFDerivAt_id x).add ((hderiv x hx).const_smul t)
    have hcontr : ∀ x y : E, ‖t • g x - t • g y‖ ≤ t * L * ‖x - y‖ := by
      intro x y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.1, mul_assoc]
      gcongr
      · exact ht.1
      · exact hlip.norm_sub_le x y
    have hinj : Function.Injective φ := by
      intro x y hxy
      have h1 : x - y = t • g y - t • g x := by
        simp only [hφ] at hxy
        rw [sub_eq_sub_iff_add_eq_add, add_comm (t • g y), hxy]
      have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
        calc ‖x - y‖ = ‖t • g y - t • g x‖ := by rw [h1]
          _ ≤ t * L * ‖y - x‖ := hcontr y x
          _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]
      have h3 : ‖x - y‖ = 0 := by
        have := norm_nonneg (x - y)
        nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    have hsurj : Function.Surjective φ := by
      intro y
      have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
      set T : E → E := fun x => y - t • g x
      have hT : ContractingWith (Real.toNNReal t * L) T := by
        refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
        · rw [← NNReal.coe_lt_coe]
          simpa [Real.coe_toNNReal _ ht.1] using htL
        · simp only [T, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ ht.1]
          rw [sub_sub_sub_cancel_left, norm_sub_rev]
          exact hcontr a b
      refine ⟨ContractingWith.fixedPoint T hT, ?_⟩
      have hfix := ContractingWith.fixedPoint_isFixedPt (f := T) hT
      set z := ContractingWith.fixedPoint T hT
      have : y - t • g z = z := hfix
      change z + t • g z = y
      nth_rewrite 1 [← this]
      exact sub_add_cancel y _
    have himage : φ '' ball (0 : E) 1 = ball (0 : E) 1 := by
      have hout : ∀ x, 1 ≤ ‖x‖ → φ x = x := fun x hx => by simp [hφ, hzero x hx]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_contra hy
        have hy' : 1 ≤ ‖φ x‖ := by simpa using hy
        have := hinj (hout (φ x) hy')
        rw [this] at hy'
        exact (not_le.mpr (mem_ball_zero_iff.mp hx)) hy'
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        refine ⟨x, ?_, rfl⟩
        by_contra hx
        have hx' : 1 ≤ ‖x‖ := by simpa using hx
        rw [hout x hx'] at hy
        exact hx hy
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
      (fun x hx => (hφ' x hx).hasFDerivWithinAt) hinj.injOn (fun _ => (1 : ℝ))
    rw [himage, setIntegral_const] at hcov
    rw [← hP t]
    rw [smul_eq_mul, mul_one] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    simp only [smul_eq_mul, mul_one]
    exact (abs_of_pos (B1_det_pos (hbd x hx) ht.1 htL)).symm
  have hPconst : P = Polynomial.C (μ.real (ball (0 : E) 1)) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite ht₀pos).mono ?_)
    intro t ht
    simp [hsmall t ht]
  have h1 := hP 1
  simp only [one_smul] at h1
  rw [h1, hPconst, Polynomial.eval_C]

end Determinant

section Ball

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Radial projection onto the unit sphere does not increase the distance to a point of the
closed unit ball. -/
theorem B1_norm_sub_le {x y : Y} (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) :
    ‖x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  set s := ‖y‖ with hs
  have hspos : 0 < s := lt_of_lt_of_le one_pos hy
  have hw : inner ℝ x y ≤ s := by
    calc inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ 1 * s := by gcongr
      _ = s := one_mul s
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hspos.le), ← hs, inv_mul_cancel₀ hspos.ne']
  have hv : s⁻¹ * s = 1 := inv_mul_cancel₀ hspos.ne'
  have hvpos : 0 < s⁻¹ := inv_pos.mpr hspos
  have key : 2 * (1 - s⁻¹) * inner ℝ x y ≤ s ^ 2 - 1 := by
    have h1 : (1 - s⁻¹) * inner ℝ x y ≤ (1 - s⁻¹) * s := by
      have : 0 ≤ 1 - s⁻¹ := by
        rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hy
      exact mul_le_mul_of_nonneg_left hw this
    have h2 : (1 - s⁻¹) * s = s - 1 := by rw [sub_mul, hv, one_mul]
    nlinarith
  nlinarith

/-- A map Lipschitz on the closed unit ball and vanishing on the sphere, extended by zero, is
Lipschitz. -/
theorem B1_lipschitz_extend {h : Y → Y} {L : ℝ≥0} (hh : LipschitzOnWith L h (closedBall 0 1))
    (h1 : ∀ x, ‖x‖ = 1 → h x = 0) :
    LipschitzWith L (fun x => if ‖x‖ ≤ 1 then h x else 0) := by
  have key : ∀ x y : Y, ‖x‖ ≤ 1 → ¬ ‖y‖ ≤ 1 → dist (h x) 0 ≤ L * dist x y := by
    intro x y hx hy
    have hy' : 1 ≤ ‖y‖ := (lt_of_not_ge hy).le
    have hypos : 0 < ‖y‖ := lt_of_lt_of_le one_pos hy'
    set z := ‖y‖⁻¹ • y
    have hz : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
    calc dist (h x) 0 = dist (h x) (h z) := by rw [h1 z hz]
      _ ≤ L * dist x z := hh.dist_le_mul x (by simpa using hx) z (by simp [hz])
      _ ≤ L * dist x y := by
        gcongr
        rw [dist_eq_norm, dist_eq_norm]
        exact B1_norm_sub_le hx hy'
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : ‖x‖ ≤ 1 <;> by_cases hy : ‖y‖ ≤ 1 <;> simp only [hx, hy, ↓reduceIte]
  · exact hh.dist_le_mul x (by simpa using hx) y (by simpa using hy)
  · exact key x y hx hy
  · rw [dist_comm, dist_comm x]; exact key y x hy hx
  · simp only [dist_self]; positivity

variable [FiniteDimensional ℝ Y]

/-- Brouwer's fixed-point theorem for `C¹` self-maps of the closed unit ball. -/
theorem B1_exists_fixedPoint_of_contDiff {f : Y → Y} (hf : ContDiff ℝ 1 f)
    (hmaps : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hno
  have hfix : ∀ x, ‖x‖ ≤ 1 → f x ≠ x := fun x hx hfx => hno ⟨x, hx, hfx⟩
  -- the retraction `r x = x + lam x • (x - f x)` onto the unit sphere
  set u : Y → Y := fun x => x - f x with hu_def
  set b : Y → ℝ := fun x => inner ℝ x (u x) with hb_def
  set D : Y → ℝ := fun x => b x ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2) with hD_def
  set lam : Y → ℝ := fun x => (√(D x) - b x) / ‖u x‖ ^ 2 with hlam_def
  set r : Y → Y := fun x => x + lam x • u x with hr_def
  set U : Set Y := {x | u x ≠ 0 ∧ 0 < D x} with hU_def
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hf
  have hb : ContDiff ℝ 1 b := contDiff_id.inner ℝ hu
  have hN : ContDiff ℝ 1 fun x => ‖u x‖ ^ 2 := hu.norm_sq ℝ
  have hD : ContDiff ℝ 1 D :=
    (hb.pow 2).add (hN.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hU_open : IsOpen U :=
    (isOpen_ne_fun hu.continuous continuous_const).inter (isOpen_lt continuous_const hD.continuous)
  have hb_eq : ∀ x, b x = ‖x‖ ^ 2 - inner ℝ x (f x) := by
    intro x
    simp only [hb_def, hu_def, inner_sub_right, real_inner_self_eq_norm_sq]
  have hb_sphere : ∀ x, ‖x‖ = 1 → 0 ≤ b x := by
    intro x hx
    have h1 : inner ℝ x (f x) ≤ 1 := by
      calc inner ℝ x (f x) ≤ ‖x‖ * ‖f x‖ := real_inner_le_norm _ _
        _ ≤ 1 * 1 := mul_le_mul hx.le (hmaps x hx.le) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [hb_eq, hx]
    linarith
  have hball_U : ∀ x, ‖x‖ ≤ 1 → x ∈ U := by
    intro x hx
    have hux : u x ≠ 0 := sub_ne_zero.mpr (hfix x hx).symm
    refine ⟨hux, ?_⟩
    have hNpos : 0 < ‖u x‖ ^ 2 := by have := norm_pos_iff.mpr hux; positivity
    rcases hx.lt_or_eq with hlt | heq
    · have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have h2 := mul_pos hNpos h1
      simp only [hD_def]
      nlinarith [sq_nonneg (b x)]
    · have hbpos : 0 < b x := by
        rcases (hb_sphere x heq).lt_or_eq with h | h
        · exact h
        · exfalso
          have h0 : inner ℝ x (f x) = 1 := by
            have := hb_eq x
            rw [heq] at this
            linarith
          have h3 : ‖u x‖ ^ 2 ≤ 0 := by
            simp only [hu_def]
            rw [norm_sub_sq_real, heq, h0]
            have := hmaps x heq.le
            nlinarith [norm_nonneg (f x)]
          exact hux (norm_eq_zero.mp
            ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm h3 (sq_nonneg _))))
      simp only [hD_def, heq]
      nlinarith
  have hr_cd : ∀ x ∈ U, ContDiffAt ℝ 1 r x := by
    intro x hx
    have hNne : ‖u x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.1)
    have hlam : ContDiffAt ℝ 1 lam x :=
      ((hD.contDiffAt.sqrt hx.2.ne').sub hb.contDiffAt).div hN.contDiffAt hNne
    exact contDiffAt_id.add (hlam.smul hu.contDiffAt)
  have hrd : ∀ x ∈ U, HasFDerivAt r (fderiv ℝ r x) x := fun x hx =>
    ((hr_cd x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hr_sq : ∀ x ∈ U, ‖r x‖ ^ 2 = 1 := by
    intro x hx
    have hNpos : 0 < ‖u x‖ ^ 2 := by have := norm_pos_iff.mpr hx.1; positivity
    have hs : √(D x) ^ 2 = D x := Real.sq_sqrt hx.2.le
    have hD' : D x = b x ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2) := rfl
    have hlam : lam x * ‖u x‖ ^ 2 = √(D x) - b x := by
      simp only [hlam_def]
      exact div_mul_cancel₀ _ hNpos.ne'
    have hexp : ‖r x‖ ^ 2 = ‖x‖ ^ 2 + 2 * (lam x * b x) + lam x ^ 2 * ‖u x‖ ^ 2 := by
      simp only [hr_def]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have key : (‖x‖ ^ 2 + 2 * (lam x * b x) + lam x ^ 2 * ‖u x‖ ^ 2) * ‖u x‖ ^ 2 =
        1 * ‖u x‖ ^ 2 := by
      have e1 : (‖x‖ ^ 2 + 2 * (lam x * b x) + lam x ^ 2 * ‖u x‖ ^ 2) * ‖u x‖ ^ 2 =
          ‖x‖ ^ 2 * ‖u x‖ ^ 2 + 2 * b x * (lam x * ‖u x‖ ^ 2) + (lam x * ‖u x‖ ^ 2) ^ 2 := by
        ring
      rw [e1, hlam]
      linear_combination hs + hD'
    rw [hexp]
    exact mul_right_cancel₀ hNpos.ne' key
  have hr_sphere : ∀ x, ‖x‖ = 1 → r x = x := by
    intro x hx
    have hDx : D x = b x ^ 2 := by
      simp only [hD_def, hx]
      ring
    have hl : lam x = 0 := by
      simp only [hlam_def, hDx, Real.sqrt_sq (hb_sphere x hx), sub_self, zero_div]
    simp only [hr_def, hl, zero_smul, add_zero]
  have hdet_zero : ∀ x ∈ ball (0 : Y) 1, (fderiv ℝ r x).det = 0 := by
    intro x hx
    have hxU : x ∈ U := hball_U x (mem_ball_zero_iff.mp hx).le
    have h1 := (hrd x hxU).norm_sq
    have h2 : HasFDerivAt (fun y => ‖r y‖ ^ 2) (0 : Y →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hr_sq y (hball_U y (mem_ball_zero_iff.mp hy).le)
    have h3 := h1.unique h2
    by_contra hdet
    have hunit : IsUnit ((fderiv ℝ r x : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨v, hv⟩ :=
      LinearMap.range_eq_top.mp ((LinearMap.isUnit_iff_range_eq_top _).mp hunit) (r x)
    have h4 := DFunLike.congr_fun h3 v
    rw [ContinuousLinearMap.coe_coe] at hv
    simp [hv, hr_sq x hxU] at h4
  -- `g = r - id` on the ball, extended by zero
  have hr_cdOn : ContDiffOn ℝ 1 r U := fun x hx => (hr_cd x hx).contDiffWithinAt
  have hr'cont : ContinuousOn (fderiv ℝ r) U := hr_cdOn.continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hKU : closedBall (0 : Y) 1 ⊆ U := fun x hx => hball_U x (mem_closedBall_zero_iff.mp hx)
  set g' : Y → Y →L[ℝ] Y := fun x => fderiv ℝ r x - ContinuousLinearMap.id ℝ Y with hg'_def
  have hg'cont : ContinuousOn g' U := hr'cont.sub continuousOn_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Y) 1).exists_bound_of_continuousOn (hg'cont.mono hKU)
  set L : ℝ≥0 := Real.toNNReal C
  have hlipK : LipschitzOnWith L (fun x => r x - x) (closedBall 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := g')
      (fun x hx => ((hrd x (hKU hx)).sub (hasFDerivAt_id x)).hasFDerivWithinAt)
      (fun x hx => ?_) (convex_closedBall 0 1)
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  set g : Y → Y := fun x => if ‖x‖ ≤ 1 then r x - x else 0 with hg_def
  have hglip : LipschitzWith L g :=
    B1_lipschitz_extend hlipK (fun x hx => by simp [hr_sphere x hx])
  have hgzero : ∀ x, 1 ≤ ‖x‖ → g x = 0 := by
    intro x hx
    rcases hx.lt_or_eq with h | h
    · simp [hg_def, not_le.mpr h]
    · simp [hg_def, ← h, hr_sphere x h.symm]
  have hgd : ∀ x ∈ ball (0 : Y) 1, HasFDerivAt g (g' x) x := by
    intro x hx
    refine ((hrd x (hball_U x (mem_ball_zero_iff.mp hx).le)).sub
      (hasFDerivAt_id x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [hg_def, (mem_ball_zero_iff.mp hy).le]
  have hg'ball : ContinuousOn g' (ball (0 : Y) 1) :=
    hg'cont.mono fun x hx => hball_U x (mem_ball_zero_iff.mp hx).le
  borelize Y
  have hint := B1_integral_det_eq (Measure.addHaar : Measure Y) hglip hgzero hgd hg'ball
  have hzero_int : ∫ x in ball (0 : Y) 1, (ContinuousLinearMap.id ℝ Y + g' x).det
      ∂(Measure.addHaar : Measure Y) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have : ContinuousLinearMap.id ℝ Y + g' x = fderiv ℝ r x := by simp [hg'_def]
    rw [this]
    exact hdet_zero x hx
  rw [hzero_int] at hint
  have hpos : 0 < (Measure.addHaar : Measure Y).real (ball (0 : Y) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- Brouwer's fixed-point theorem for the closed unit ball. -/
theorem B1_exists_fixedPoint {f : Y → Y} (hf : ContinuousOn f (closedBall 0 1))
    (hmaps : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ f x = x := by
  by_contra hno
  have hfix : ∀ x, ‖x‖ ≤ 1 → f x ≠ x := fun x hx hfx => hno ⟨x, hx, hfx⟩
  have hdc : ContinuousOn (fun x => dist x (f x)) (closedBall (0 : Y) 1) :=
    continuous_dist.comp_continuousOn (continuousOn_id.prodMk hf)
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : Y) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) hdc
  set m := dist x₀ (f x₀)
  have hm : 0 < m := dist_pos.mpr (hfix x₀ (mem_closedBall_zero_iff.mp hx₀)).symm
  -- extend `f` continuously to the whole space through the radial projection
  set π : Y → Y := fun x => (max 1 ‖x‖)⁻¹ • x with hπ_def
  have hmax : ∀ x : Y, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hπc : Continuous π :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hmax x).ne').smul continuous_id
  have hπK : ∀ x, π x ∈ closedBall (0 : Y) 1 := by
    intro x
    rw [mem_closedBall_zero_iff, hπ_def, norm_smul, norm_inv, Real.norm_of_nonneg (hmax x).le,
      inv_mul_le_iff₀ (hmax x), mul_one]
    exact le_max_right _ _
  have hπid : ∀ x : Y, ‖x‖ ≤ 1 → π x = x := fun x hx => by simp [hπ_def, max_eq_left hx]
  set F : Y → Y := fun x => f (π x) with hF_def
  have hFc : Continuous F := hf.comp_continuous hπc hπK
  set ε := m / 3 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hFδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Y) 2).uniformContinuousOn_of_continuous hFc.continuousOn) ε hε
  obtain ⟨g, hgc, hg⟩ := hFc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  have hgF : ∀ a : Y, ‖a‖ ≤ 1 → dist (g a) (f a) ≤ ε := by
    intro a ha
    have hFa : F a = f a := by simp [hF_def, hπid a ha]
    rw [← hFa]
    refine hg a ε fun x hx => ?_
    rw [mem_ball, lt_min_iff] at hx
    refine (hFδ x ?_ a ?_ hx.2).le
    · rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' x a
      rw [dist_eq_norm] at hx
      linarith [hx.1]
    · rw [mem_closedBall_zero_iff]
      linarith
  set h : Y → Y := fun x => (1 + ε)⁻¹ • g x with hh_def
  have hhc : ContDiff ℝ 1 h := (hgc.of_le (by norm_num)).const_smul _
  have hgh : ∀ x, g x = (1 + ε) • h x := by
    intro x
    simp only [hh_def, smul_smul, mul_inv_cancel₀ (by positivity : (1 + ε) ≠ 0), one_smul]
  have hhmaps : ∀ a : Y, ‖a‖ ≤ 1 → ‖h a‖ ≤ 1 := by
    intro a ha
    have h1 : ‖g a‖ ≤ 1 + ε := by
      calc ‖g a‖ = ‖(g a - f a) + f a‖ := by rw [sub_add_cancel]
        _ ≤ ‖g a - f a‖ + ‖f a‖ := norm_add_le _ _
        _ ≤ ε + 1 := by
          rw [← dist_eq_norm]
          exact add_le_add (hgF a ha) (hmaps a ha)
        _ = 1 + ε := add_comm _ _
    rw [hgh a, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : 0 < 1 + ε := by positivity
    nlinarith [norm_nonneg (h a)]
  obtain ⟨x, hx, hhx⟩ := B1_exists_fixedPoint_of_contDiff hhc hhmaps
  have h1 : dist (h x) (g x) ≤ ε := by
    rw [dist_eq_norm, hgh x]
    have : h x - (1 + ε) • h x = -(ε • h x) := by
      rw [add_smul, one_smul]
      abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    have := hhmaps x hx
    nlinarith
  have h2 := hgF x hx
  have hmx : m ≤ dist x (f x) := by
    have h := hmin (mem_closedBall_zero_iff.mpr hx)
    exact h
  have : dist x (f x) ≤ 2 * ε := by
    calc dist x (f x) = dist (h x) (f x) := by rw [hhx]
      _ ≤ dist (h x) (g x) + dist (g x) (f x) := dist_triangle _ _ _
      _ ≤ ε + ε := add_le_add h1 h2
      _ = 2 * ε := by ring
  rw [hε_def] at this
  linarith

end Ball

end Helpers

/-- A field on a finite-dimensional real inner product space, continuous on the closed ball of
radius `R > 0` and pointing strictly outward on its sphere, has a zero in the ball. -/
theorem exists_zero_of_outward_pairing {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (B : Y → Y) (R : ℝ) (hR : 0 < R)
    (hc : ContinuousOn B (Metric.closedBall 0 R))
    (hb : ∀ y : Y, ‖y‖ = R → 0 < inner ℝ (B y) y) :
    ∃ y : Y, ‖y‖ ≤ R ∧ B y = 0 := by
  by_contra hno
  have hnz : ∀ y : Y, ‖y‖ ≤ R → B y ≠ 0 := fun y hy hBy => hno ⟨y, hy, hBy⟩
  have hRy : ∀ y : Y, ‖y‖ ≤ 1 → ‖R • y‖ ≤ R := by
    intro y hy
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith [norm_nonneg y]
  have hBc : ContinuousOn (fun y : Y => B (R • y)) (Metric.closedBall 0 1) :=
    hc.comp (continuous_const_smul R).continuousOn fun y hy =>
      mem_closedBall_zero_iff.mpr (hRy y (mem_closedBall_zero_iff.mp hy))
  have hBne : ∀ y : Y, ‖y‖ ≤ 1 → ‖B (R • y)‖ ≠ 0 := fun y hy =>
    norm_ne_zero_iff.mpr (hnz _ (hRy y hy))
  have hFc : ContinuousOn (fun y : Y => -(‖B (R • y)‖⁻¹ • B (R • y))) (Metric.closedBall 0 1) :=
    ((hBc.norm.inv₀ fun y hy => hBne y (mem_closedBall_zero_iff.mp hy)).smul hBc).neg
  have hFn : ∀ y : Y, ‖y‖ ≤ 1 → ‖-(‖B (R • y)‖⁻¹ • B (R • y))‖ = 1 := by
    intro y hy
    rw [norm_neg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hBne y hy)
  obtain ⟨y, hy, hFy⟩ := B1_exists_fixedPoint hFc fun y hy => (hFn y hy).le
  have hy1 : ‖y‖ = 1 := by
    rw [← hFy]
    exact hFn y hy
  have hpos := hb (R • y) (by rw [norm_smul, Real.norm_of_nonneg hR.le, hy1, mul_one])
  have hn : ‖B (R • y)‖⁻¹ * ‖B (R • y)‖ ^ 2 = ‖B (R • y)‖ := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ (hBne y hy), one_mul]
  have key : inner ℝ (B (R • y)) (R • y) = -(R * ‖B (R • y)‖) := by
    calc inner ℝ (B (R • y)) (R • y) = R * inner ℝ (B (R • y)) y := real_inner_smul_right _ _ _
      _ = R * inner ℝ (B (R • y)) (-(‖B (R • y)‖⁻¹ • B (R • y))) := by rw [hFy]
      _ = -(R * ‖B (R • y)‖) := by
        rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
        ring
  have := mul_pos hR (norm_pos_iff.mpr (hnz _ (hRy y hy)))
  linarith

end PLaplace

end
