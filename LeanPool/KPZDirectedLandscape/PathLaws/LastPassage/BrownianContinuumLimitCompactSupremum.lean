/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitCompactMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitParabolicTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.FourDimensionalBoxCovering
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.CountableBound
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.Transfer
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! Moment bounds on the compact limiting field. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- The dense-set thirtieth Hölder seminorm has bounded expectation for a
certified limit law, by `brownian_continuum_limit_compact_increment_moment`,
`four_dimensional_box_coveringNumber_le`, and `kc_metric_countable_bound` (DOV §11). -/
theorem brownian_continuum_limit_compact_dense_holder_moment
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ D : Set (brownianPhysicalRectangle R a b c d), D.Countable →
        ∫⁻ g, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
          ENNReal.ofReal (dist (g (brownianRectanglePoint R a b c d hbc u))
            (g (brownianRectanglePoint R a b c d hbc v)) ^ (30 : ℝ) /
            dist (u : brownianPhysicalRectangle R a b c d) v ^ ((1 / 60 : ℝ) * 30)))
          ∂P.toMeasure ≤ ENNReal.ofReal M := by
  classical
  let K := brownianPhysicalRectangle R a b c d
  let B : ℝ := 1 + |R| + |a| + |b| + |c| + |d|
  have hB : 0 < B := by dsimp [B]; positivity
  -- Bound each coordinate by one fixed containing box.
  have hbox : ∀ x ∈ K, ∀ i, |x i| ≤ B := by
    intro x hx i
    have h := rectangle_coordinates R a b c d ⟨x, hx⟩
    fin_cases i
    · dsimp [B]; have := le_abs_self R; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c,
      abs_nonneg d]
    · dsimp [B]; have := le_abs_self R; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c,
      abs_nonneg d]
    · apply abs_le.mpr
      dsimp [B]
      constructor <;> linarith [h.2.2.1.1, h.2.2.1.2, neg_abs_le a, le_abs_self b, abs_nonneg R,
        abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    · apply abs_le.mpr
      dsimp [B]
      constructor <;> linarith [h.2.2.2.1, h.2.2.2.2, neg_abs_le c, le_abs_self d, abs_nonneg R,
        abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  obtain ⟨htb, hcover⟩ := four_dimensional_box_coveringNumber_le K B hB hbox
  obtain ⟨A, hA, hmom⟩ := brownian_continuum_limit_compact_increment_moment R a b c d hR hab hbc hcd
  obtain ⟨L, hL⟩ := kc_metric_countable_bound ((4 * B)^4) 4 30 5 (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max (A * L (1/60) (Metric.diam (Set.univ : Set K))) 0, le_max_right _ _, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd D hD
  -- Apply the countable Kolmogorov–Chentsov estimate to the actual law.
  have hb := hL K htb hcover ℝ C(X, ℝ) P.toMeasure
    (fun x g => g (brownianRectanglePoint R a b c d hbc x))
    (fun x => ContinuousMap.measurable_eval _) A hA
    (by intro x y; simpa only [show (30 : ℝ) / 6 = 5 by norm_num] using
      hmom μ W hW hind P φ hφ hfd x y)
    (1/60) (by norm_num) D hD
  exact hb.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- The dense moment estimate yields a polynomial Hölder tail on all pairs, by
`brownian_continuum_limit_compact_dense_holder_moment` and
`iSup_dist_rpow_div_le_of_dense` (DOV §11). -/
theorem brownian_continuum_limit_compact_holder_tail
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ L : ℝ, 0 < L → P.toMeasure {g | ∃ x y : brownianPhysicalRectangle R a b c d,
        L * dist x y ^ (1 / 60 : ℝ) < dist (g (brownianRectanglePoint R a b c d hbc x))
          (g (brownianRectanglePoint R a b c d hbc y))} ≤ ENNReal.ofReal (M / L ^ 30) := by
  classical
  let K := brownianPhysicalRectangle R a b c d
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle R a b c
    d)
  have : TopologicalSpace.SeparableSpace K :=
    TopologicalSpace.isSeparable_univ_iff.mp isCompact_univ.totallyBounded.isSeparable
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable ↥D := hDc.to_subtype
  obtain ⟨M, hM, hmom⟩ := brownian_continuum_limit_compact_dense_holder_moment R a b c d hR hab hbc
    hcd
  refine ⟨M, hM, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd L hL
  let Z : C(X, ℝ) → ℝ≥0∞ := fun g =>
    ⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
      ENNReal.ofReal (dist (g (brownianRectanglePoint R a b c d hbc u))
        (g (brownianRectanglePoint R a b c d hbc v)) ^ (30 : ℝ) /
        dist (u : K) v ^ ((1 / 60 : ℝ) * 30))
  -- The countable supremum is measurable, so Markov applies to its moment.
  have hZ : Measurable Z := by
    apply Measurable.iSup; intro u
    apply Measurable.iSup; intro v
    apply Measurable.iSup; intro _
    exact ((((ContinuousMap.measurable_eval (brownianRectanglePoint R a b c d hbc u)).dist
      (ContinuousMap.measurable_eval (brownianRectanglePoint R a b c d hbc v))).pow_const (30 :
        ℝ)).div_const _).ennreal_ofReal
  have htail : P.toMeasure {g | ENNReal.ofReal (L ^ 30) ≤ Z g} ≤ ENNReal.ofReal (M / L ^ 30) := by
    calc
      _ ≤ (∫⁻ g, Z g ∂P.toMeasure) / ENNReal.ofReal (L ^ 30) :=
        meas_ge_le_lintegral_div hZ.aemeasurable ((ENNReal.ofReal_pos.mpr (pow_pos hL _)).ne')
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M / ENNReal.ofReal (L ^ 30) := by
        gcongr
        exact hmom μ W hW hind P φ hφ hfd D hDc
      _ = ENNReal.ofReal (M / L ^ 30) := (ENNReal.ofReal_div_of_pos (pow_pos hL _)).symm
  -- Continuity of the rectangle embedding transfers the dense bound to all pairs.
  apply (measure_mono ?_).trans htail
  intro g hg
  by_contra hn
  have hsmall : Z g ≤ ENNReal.ofReal (L ^ 30) := le_of_not_ge hn
  obtain ⟨x, y, hxy⟩ := hg
  by_cases hne : x = y
  · subst y
    simp only [dist_self, Real.zero_rpow (by norm_num : (1 / 60 : ℝ) ≠ 0), mul_zero,
      lt_self_iff_false] at hxy
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hemb : Continuous (brownianRectanglePoint R a b c d hbc) := by
    exact continuous_subtypeVal.subtype_mk _
  have hratio : dist (g (brownianRectanglePoint R a b c d hbc x))
      (g (brownianRectanglePoint R a b c d hbc y)) ^ (30 : ℝ) /
      dist x y ^ ((1 / 60 : ℝ) * 30) ≤ L ^ 30 := by
    apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hL.le _)).mp
    have hterm : ENNReal.ofReal (dist (g (brownianRectanglePoint R a b c d hbc x))
      (g (brownianRectanglePoint R a b c d hbc y)) ^ (30 : ℝ) /
      dist x y ^ ((1 / 60 : ℝ) * 30)) ≤
      (⨆ (u : K) (v : K) (_ : u ≠ v), ENNReal.ofReal
        (dist (g (brownianRectanglePoint R a b c d hbc u))
          (g (brownianRectanglePoint R a b c d hbc v)) ^ (30 : ℝ) /
          dist u v ^ ((1 / 60 : ℝ) * 30))) :=
      le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hne le_rfl))
    exact hterm.trans ((iSup_dist_rpow_div_le_of_dense hD (g.continuous.comp hemb) (by norm_num : (0
      : ℝ) < 30)).trans hsmall)
  have hpow : dist (g (brownianRectanglePoint R a b c d hbc x))
      (g (brownianRectanglePoint R a b c d hbc y)) ^ (30 : ℝ) ≤
      (L * dist x y ^ (1 / 60 : ℝ)) ^ (30 : ℝ) := by
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg hd.le _),
      show (30 : ℝ) = (30 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_mul hd.le]
    convert (div_le_iff₀ (Real.rpow_pos_of_pos hd ((1 / 60 : ℝ) * 30))).mp hratio using 1 <;>
      norm_num [Real.rpow_natCast]
  exact (not_lt_of_ge ((Real.rpow_le_rpow_iff dist_nonneg
    (mul_nonneg hL.le (Real.rpow_nonneg hd.le _)) (by norm_num : (0 : ℝ) < 30)).mp hpow)) hxy

private theorem exp_neg_le_four_div_sq (x : ℝ) (hx : 0 < x) :
    Real.exp (-x) ≤ 4 / x ^ 2 := by
  -- Two first-order exponential bounds provide the quadratic denominator.
  have h := Real.add_one_le_exp (x / 2)
  have hs : (1 + x / 2) ^ 2 ≤ Real.exp x := by
    calc
      (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := by nlinarith [Real.exp_pos (x / 2)]
      _ = Real.exp x := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hp : x ^ 2 ≤ 4 * Real.exp x := by nlinarith
  rw [Real.exp_neg]
  apply (le_div_iff₀ (sq_pos_of_pos hx)).2
  exact (inv_mul_le_iff₀ (Real.exp_pos x)).2 (by nlinarith)

/-- A certified limit has a polynomial absolute tail at each fixed strict-time
point, by `brownian_continuum_limit_one_point_abs_tail` (DOV §11). -/
theorem brownian_continuum_limit_fixed_point_polynomial_tail (z : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (v : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W v (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (v j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ t : ℝ, 1 ≤ t → P.toMeasure.real {g | t / 2 < |g z|} ≤ C / t ^ 2 := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_continuum_limit_one_point_abs_tail
  let a : ℝ := 3 * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3)
  let b : ℝ := |(z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|
  let T : ℝ := max (4 * b) (4 * a) + 1
  let C : ℝ := max (T ^ 2) (4 * K * (4 * a) ^ 2 / c ^ 2)
  have ha : 0 < a := by dsimp [a]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (sub_pos.mpr
    z.property) _)
  have hb : 0 ≤ b := abs_nonneg _
  have hT : 0 < T := by dsimp [T]; have := le_max_left (4*b) (4*a); positivity
  have hC : 0 ≤ C := le_trans (sq_nonneg T) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd t ht
  have htpos : 0 < t := by linarith
  by_cases hsmall : t ≤ T
  · -- On the bounded range, probability is at most one.
    apply (measureReal_le_one (μ := P.toMeasure)).trans
    apply (le_div_iff₀ (sq_pos_of_pos htpos)).2
    have := le_max_left (T ^ 2) (4 * K * (4 * a) ^ 2 / c ^ 2)
    dsimp [C]
    nlinarith
  · -- Above the cutoff, compare the raw and centered events.
    have hlarge : T < t := lt_of_not_ge hsmall
    have hta : 4 * a ≤ t := by dsimp [T] at hlarge; linarith [le_max_right (4*b) (4*a)]
    have htb : 4 * b ≤ t := by dsimp [T] at hlarge; linarith [le_max_left (4*b) (4*a)]
    let m := t / (4 * a)
    have hm : 1 ≤ m := by dsimp [m]; exact (le_div_iff₀ (by positivity)).2 (by linarith)
    have hmpow : m ≤ m ^ ((3 : ℝ) / 2) := by
      calc
        m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
        _ ≤ m ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
    have hsub : {g : C(X, ℝ) | t / 2 < |g z|} ⊆
        {g | 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) <
          |g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|} := by
      intro g hg
      have htri := abs_add_le (g z + (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2))
        (-( (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)))
      have heq : 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) = t / 4 := by
        calc
          _ = m * a := by dsimp [a]; ring
          _ = t / 4 := by dsimp [m]; field_simp
      change 3 * m * (z.val 3 - z.val 2) ^ ((1 : ℝ) / 3) < |g z +
          (z.val 1 - z.val 0) ^ 2 / (z.val 3 - z.val 2)|
      rw [heq]
      simp only [add_neg_cancel_right, abs_neg] at htri
      change t / 2 < |g z| at hg
      dsimp [b] at htb
      linarith
    have hpoly := exp_neg_le_four_div_sq (c * m) (by positivity)
    have hexp : Real.exp (-c * m ^ ((3 : ℝ) / 2)) ≤ Real.exp (-(c * m)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hbase : P.toMeasure.real {g | t / 2 < |g z|} ≤ K * (4 / (c * m) ^ 2) :=
      (measureReal_mono hsub).trans ((htail μ W hW hind P φ hφ hfd z m (by linarith)).trans
        ((mul_le_mul_of_nonneg_left hexp hK.le).trans (mul_le_mul_of_nonneg_left hpoly hK.le)))
    apply hbase.trans
    have hconstant : 4 * K * (4 * a) ^ 2 / c ^ 2 ≤ C := le_max_right _ _
    calc
      K * (4 / (c * m) ^ 2) = (4 * K * (4 * a) ^ 2 / c ^ 2) / t ^ 2 := by
        dsimp [m]
        field_simp
      _ ≤ C / t ^ 2 := div_le_div_of_nonneg_right hconstant (sq_nonneg t)

/-- A compact-rectangle absolute violation event is measurable by continuity of
point evaluation, as used in `brownian_continuum_limit_one_point_abs_tail` (DOV §11). -/
theorem measurableSet_brownian_compact_absolute_violation
    (R a b c d : ℝ) (hbc : b < c) (t : ℝ) :
    MeasurableSet {g : C(X, ℝ) | ∃ x : brownianPhysicalRectangle R a b c d,
      t < |g (brownianRectanglePoint R a b c d hbc x)|} := by
  -- The event is the union of open evaluation inequalities.
  have hopen : IsOpen {g : C(X, ℝ) | ∃ x : brownianPhysicalRectangle R a b c d,
      t < |g (brownianRectanglePoint R a b c d hbc x)|} := by
    have heq : {g : C(X, ℝ) | ∃ x : brownianPhysicalRectangle R a b c d,
        t < |g (brownianRectanglePoint R a b c d hbc x)|} =
        ⋃ x : brownianPhysicalRectangle R a b c d,
          {g : C(X, ℝ) | t < |g (brownianRectanglePoint R a b c d hbc x)|} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [heq]
    exact isOpen_iUnion (fun x => isOpen_lt continuous_const
      ((continuous_eval_const (brownianRectanglePoint R a b c d hbc x)).abs))
  exact hopen.measurableSet

/-- On each nonempty closed strict-time rectangle, the absolute limiting field
has a summable polynomial tail, by
`brownian_continuum_limit_compact_holder_tail` and
`brownian_continuum_limit_fixed_point_polynomial_tail` (DOV §11). -/
theorem brownian_continuum_limit_compact_supremum_tail
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ r : ℝ, 0 ≤ r → P.toMeasure.real {g | ∃ x : brownianPhysicalRectangle R a b c d,
        r + 1 < |g (brownianRectanglePoint R a b c d hbc x)|} ≤ C / (1 + r) ^ 2 := by
  classical
  let K := brownianPhysicalRectangle R a b c d
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_brownianPhysicalRectangle R a b c d)
  obtain ⟨x₀, hx₀⟩ := brownianPhysicalRectangle_nonempty R a b c d hR hab hcd
  let o : K := ⟨x₀, hx₀⟩
  let H : ℝ := max (Metric.diam (Set.univ : Set K) ^ (1 / 60 : ℝ)) 1
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M, hM, hholder⟩ := brownian_continuum_limit_compact_holder_tail R a b c d hR hab hbc hcd
  obtain ⟨A, hA, hpoint⟩ := brownian_continuum_limit_fixed_point_polynomial_tail
    (brownianRectanglePoint R a b c d hbc o)
  refine ⟨A + M * (2 * H) ^ 30, by positivity, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd r hr
  let t : ℝ := 1 + r
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let L : ℝ := t / (2 * H)
  have hL : 0 < L := div_pos htpos (by positivity)
  let E : Set C(X, ℝ) := {g | ∃ x y : K,
    L * dist x y ^ (1 / 60 : ℝ) < dist (g (brownianRectanglePoint R a b c d hbc x))
      (g (brownianRectanglePoint R a b c d hbc y))}
  -- Outside the anchor and increment events, every value is at most t.
  have hsub : {g : C(X, ℝ) | ∃ x : K,
      r + 1 < |g (brownianRectanglePoint R a b c d hbc x)|} ⊆
      {g | t / 2 < |g (brownianRectanglePoint R a b c d hbc o)|} ∪ E := by
    intro g hg
    by_contra hn
    have hn' := not_or.mp hn
    have hanchor : |g (brownianRectanglePoint R a b c d hbc o)| ≤ t / 2 := le_of_not_gt hn'.1
    obtain ⟨x, hx⟩ := hg
    have hinc : dist (g (brownianRectanglePoint R a b c d hbc x))
        (g (brownianRectanglePoint R a b c d hbc o)) ≤ L * dist x o ^ (1 / 60 : ℝ) := by
      exact le_of_not_gt (fun h => hn'.2 ⟨x, o, h⟩)
    have hd : dist x o ^ (1 / 60 : ℝ) ≤ H := by
      apply le_trans _ (le_max_left _ _)
      exact Real.rpow_le_rpow dist_nonneg
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ o))
        (by norm_num)
    have hLH : L * H = t / 2 := by dsimp [L]; field_simp
    have hbound := (mul_le_mul_of_nonneg_left hd hL.le).trans_eq hLH
    have htri := abs_add_le
      (g (brownianRectanglePoint R a b c d hbc x) - g (brownianRectanglePoint R a b c d hbc o))
      (g (brownianRectanglePoint R a b c d hbc o))
    rw [sub_add_cancel] at htri
    rw [Real.dist_eq] at hinc
    dsimp [t] at hanchor hbound
    linarith
  -- Transfer the ENNReal Markov bound to real probabilities, then lower the exponent.
  have hE : P.toMeasure.real E ≤ M / L ^ 30 := by
    have h := hholder μ W hW hind P φ hφ hfd L hL
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hM (pow_nonneg hL.le _)))
  have hpoly : M / L ^ 30 ≤ (M * (2 * H) ^ 30) / t ^ 2 := by
    calc
      M / L ^ 30 = (M * (2 * H) ^ 30) / t ^ 30 := by
        dsimp [L]; field_simp
      _ ≤ (M * (2 * H) ^ 30) / t ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos htpos)
          (pow_le_pow_right₀ ht (by norm_num : 2 ≤ 30))
  -- The union bound combines the anchor tail with the uniform increment tail.
  calc
    _ ≤ P.toMeasure.real ({g | t / 2 < |g (brownianRectanglePoint R a b c d hbc o)|} ∪ E) :=
      measureReal_mono hsub
    _ ≤ P.toMeasure.real {g | t / 2 < |g (brownianRectanglePoint R a b c d hbc o)|} +
        P.toMeasure.real E := measureReal_union_le _ _
    _ ≤ A / t ^ 2 + (M * (2 * H) ^ 30) / t ^ 2 :=
      add_le_add (hpoint μ W hW hind P φ hφ hfd t ht) (hE.trans hpoly)
    _ = (A + M * (2 * H) ^ 30) / (1 + r) ^ 2 := by rw [← add_div]

end PathLaws.DL
