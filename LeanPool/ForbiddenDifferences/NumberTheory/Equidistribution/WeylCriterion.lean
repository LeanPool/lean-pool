/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib at the initial release.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/NumberTheory/Equidistribution/WeylCriterion.lean
-/

public import LeanPool.ForbiddenDifferences.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Weyl's Criterion and Petersen's Uniform Criterion for Distribution Modulo One

This module establishes harmonic and functional characterizations of equidistribution and
well-distribution modulo one for sequences $s : \mathbb{N} \to \mathbb{R}$, together with symmetry
permanence and residue-class synthesis modulo $M \ge 1$:

- Shifted exponential-sum bounds and `BddAbove` supremum guards for normalized Weyl sums.
- Petersen's uniform criterion and continuous/periodic observable characterizations of
  well-distribution modulo one.
- Classical Weyl's criterion and continuous/periodic observable characterizations of
  equidistribution modulo one, derived from a unified shift-family engine.
- Symmetry permanence under translation, negation, and nonzero integer scaling, together with
  residue-class synthesis across arithmetic progressions $k \mapsto s(Mk + r)$.

## Main declarations

- `Real.bddAbove_range_norm_stdExp_avg`, `Real.norm_stdExp_avg_le_iSup`,
  `Real.iSup_norm_stdExp_avg_le_one`: boundedness and supremum guards for shifted exponential sums.
- `Real.isWellDistributedModOne_iff_tendsto_iSup_stdExp`,
  `Real.isWellDistributedModOne_iff_forall_continuousMap`,
  `Real.isWellDistributedModOne_iff_forall_periodic`: Petersen's uniform criteria.
- `Real.isEquidistributedModOne_iff_tendsto_stdExp`,
  `Real.isEquidistributedModOne_iff_forall_continuousMap`,
  `Real.isEquidistributedModOne_iff_forall_periodic`: Weyl's equidistribution criteria.
- `Real.isWellDistributedModOne_of_arithProg`, `Real.isEquidistributedModOne_of_arithProg`:
  synthesis across arithmetic progressions $k \mapsto s(Mk + r)$.
-/

@[expose] public section

namespace Real

/-! ### Shifted exponential-sum bounds and supremum guards -/

/-- The norm of $\sum_{n=1}^N e(f(n))$ never exceeds $N$. -/
theorem norm_sum_stdExp_Icc_le (f : ℕ → ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (f n)‖ ≤ (N : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp)

/-- Every normalized shifted exponential sum $N^{-1} \sum_{n=1}^N e(h s_{n+m})$ has norm $\le 1$. -/
theorem norm_stdExp_avg_le_one (s : ℕ → ℝ) (h : ℝ) (N m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + m))‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN), mul_one]
    exact norm_sum_stdExp_Icc_le (fun n ↦ h * s (n + m)) N

/-- For any $h \in \mathbb{R}$, the shifted exponential-average norms are bounded above by $1$. -/
theorem bddAbove_range_norm_stdExp_avg_real (s : ℕ → ℝ) (h : ℝ) (N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + m))‖) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact norm_stdExp_avg_le_one s h N m⟩

/-- For any $h \in \mathbb{N}$, the shifted exponential-average norms are bounded above. -/
theorem bddAbove_range_norm_stdExp_avg (s : ℕ → ℝ) (h N : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖) :=
  bddAbove_range_norm_stdExp_avg_real s (h : ℝ) N

/-- Every shifted exponential average at shift $m$ is bounded by the supremum over all shifts. -/
theorem norm_stdExp_avg_le_iSup (s : ℕ → ℝ) (h N m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖ ≤
      ⨆ k : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + k))‖ :=
  le_ciSup (bddAbove_range_norm_stdExp_avg s h N) m

/-- The supremum of norms of shifted exponential averages over $m \in \mathbb{N}$ is nonnegative. -/
theorem iSup_norm_stdExp_avg_nonneg (s : ℕ → ℝ) (h N : ℕ) :
    0 ≤ ⨆ m : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖ :=
  (norm_nonneg _).trans (norm_stdExp_avg_le_iSup s h N 0)

/-- The supremum of norms of shifted exponential averages over $m \in \mathbb{N}$ is at most $1$. -/
theorem iSup_norm_stdExp_avg_le_one (s : ℕ → ℝ) (h N : ℕ) :
    (⨆ m : ℕ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖) ≤ 1 :=
  ciSup_le fun m ↦ norm_stdExp_avg_le_one s (h : ℝ) N m

/-! ### Internal unified shift-family harmonic and discrepancy engine -/

private noncomputable abbrev fractProp (s : ℕ → ℝ) (a b : ℝ) (N m : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n ↦
    a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) / (N : ℝ)

private noncomputable abbrev expAvg (s : ℕ → ℝ) (h : ℝ) (N m : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + m))

private noncomputable abbrev circleDisc (s : ℕ → ℝ) (f : C(UnitAddCircle, ℂ)) (N m : ℕ) : ℝ :=
  ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (s (n + m))) -
    ∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖

private noncomputable abbrev perDisc (s : ℕ → ℝ) (f : ℝ → ℝ) (N m : ℕ) : ℝ :=
  |(N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (s (n + m))) - ∫ x in (0 : ℝ)..1, f x|

private lemma circleDisc_le_two_norm (s : ℕ → ℝ) (f : C(UnitAddCircle, ℂ)) (N m : ℕ) :
    circleDisc s f N m ≤ 2 * ‖f‖ := by
  have h1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s (n + m))‖ ≤ ‖f‖ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ f.norm_coe_le_norm _).trans_eq (by simp))
  have h2 : ‖∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖ ≤ ‖f‖ :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (MeasureTheory.integrable_const _)
        (Filter.Eventually.of_forall fun t ↦ f.norm_coe_le_norm t)).trans_eq (by simp))
  linarith [norm_sub_le ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s (n + m)))
    (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle)]

private lemma circleDisc_add_le (s : ℕ → ℝ) (f g : C(UnitAddCircle, ℂ)) (N m : ℕ) :
    circleDisc s (f + g) N m ≤ circleDisc s f N m + circleDisc s g N m := by
  have hi (φ : C(UnitAddCircle, ℂ)) : MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  dsimp only [circleDisc]
  change ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, (f (s (n + m)) + g (s (n + m)))) -
    ∫ t : UnitAddCircle, (f t + g t) ∂AddCircle.haarAddCircle‖ ≤ _
  rw [MeasureTheory.integral_add (hi f) (hi g), Finset.sum_add_distrib, mul_add, add_sub_add_comm]
  exact norm_add_le _ _

private noncomputable def liftPeriodic (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) : C(UnitAddCircle, ℂ) :=
  ⟨fun z ↦ (hper.lift z : ℂ), Complex.continuous_ofReal.comp (continuous_coinduced_dom.mpr hf)⟩

@[simp] private lemma liftPeriodic_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f 1) (x : ℝ) :
    liftPeriodic f hf hper (x : UnitAddCircle) = (f x : ℂ) := rfl

private lemma circleDisc_liftPeriodic_eq (s : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Function.Periodic f 1) (N m : ℕ) :
    circleDisc s (liftPeriodic f hf hper) N m = perDisc s f N m := by
  have hint : (∫ t : UnitAddCircle, liftPeriodic f hf hper t ∂AddCircle.haarAddCircle) =
      ((∫ x in (0 : ℝ)..1, f x : ℝ) : ℂ) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0]
    simp only [zero_add, liftPeriodic_coe]; exact intervalIntegral.integral_ofReal
  dsimp only [circleDisc, perDisc]; rw [hint]
  simp only [liftPeriodic_coe, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

private noncomputable def fractSublevel (s : ℕ → ℝ) (N m K j : ℕ) : Finset ℕ :=
  if j = 0 then ∅ else (Finset.Icc 1 N).filter fun n ↦
    0 ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ (j : ℝ) / (K : ℝ)

private lemma fractSublevel_mono (s : ℕ → ℝ) (N m K j : ℕ) :
    fractSublevel s N m K j ⊆ fractSublevel s N m K (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [fractSublevel]
  simp only [fractSublevel, hj.ne', Nat.succ_ne_zero j, ↓reduceIte]
  intro n hn; rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hn.2.2.trans (by gcongr; exact Nat.le_succ j)⟩

private noncomputable def fractSlice (s : ℕ → ℝ) (N m K j : ℕ) : Finset ℕ :=
  fractSublevel s N m K (j + 1) \ fractSublevel s N m K j

private lemma sum_fractSlice_eq_sum_Icc {E : Type*} [AddCommGroup E] {K : ℕ} (hK : 1 ≤ K)
    (s : ℕ → ℝ) (N m : ℕ) (g : ℕ → E) :
    ∑ j ∈ Finset.range K, ∑ n ∈ fractSlice s N m K j, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  have hK0 : K ≠ 0 := Nat.one_le_iff_ne_zero.mp hK
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
  have hself : fractSublevel s N m K K = Finset.Icc 1 N := by
    simp only [fractSublevel, hK0, ↓reduceIte, div_self hKR]
    exact Finset.filter_eq_self.mpr fun _ _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  dsimp only [fractSlice]
  simp_rw [fun j ↦ Finset.sum_sdiff_eq_sub (f := g) (fractSublevel_mono s N m K j)]
  rw [Finset.sum_range_sub (fun j ↦ ∑ n ∈ fractSublevel s N m K j, g n) K, hself]
  simp [fractSublevel]

private lemma norm_stdExp_sub_le_of_mem_fractSlice {K : ℕ} {s : ℕ → ℝ} {N m h j n : ℕ}
    (hn : n ∈ fractSlice s N m K j) :
    ‖CircleMethod.stdExp ((h : ℝ) * s (n + m)) -
        CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / (K : ℝ)))‖ ≤
      2 * Real.pi * (h : ℝ) / (K : ℝ) := by
  rw [fractSlice, Finset.mem_sdiff] at hn; rcases hn with ⟨hn1, hn0⟩
  simp only [fractSublevel, Nat.succ_ne_zero j, ↓reduceIte, Finset.mem_filter] at hn1
  have habs : |Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ)| ≤ 1 / (K : ℝ) := by
    have hup : Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ) ≤ 1 / (K : ℝ) := by
      have h1 := hn1.2.2; push_cast at h1; rw [add_div] at h1; linarith
    have hlo : 0 ≤ Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [hn1.2.1]
      simp only [fractSublevel, hj.ne', ↓reduceIte, Finset.mem_filter] at hn0
      linarith [show ¬ Int.fract (s (n + m)) ≤ (j : ℝ) / (K : ℝ) from
        fun hle ↦ hn0 ⟨hn1.1, hn1.2.1, hle⟩]
    rwa [abs_of_nonneg hlo]
  rw [CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_fract (s (n + m)),
    ← CircleMethod.stdExp_nat_mul, CircleMethod.norm_stdExp_sub_stdExp_eq_norm_sub_one,
    show (h : ℝ) * Int.fract (s (n + m)) - (h : ℝ) * ((j : ℝ) / (K : ℝ)) =
      (h : ℝ) * (Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ)) by ring]
  calc ‖CircleMethod.stdExp ((h : ℝ) * (Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ))) - 1‖
    _ ≤ 2 * Real.pi * |(h : ℝ) * (Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ))| :=
      CircleMethod.norm_stdExp_sub_one_le _
    _ = 2 * Real.pi * (h : ℝ) * |Int.fract (s (n + m)) - (j : ℝ) / (K : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h), ← mul_assoc]
    _ ≤ 2 * Real.pi * (h : ℝ) * (1 / (K : ℝ)) := by gcongr
    _ = 2 * Real.pi * (h : ℝ) / (K : ℝ) := by ring

private lemma sum_stdExp_grid_eq_zero {h M : ℕ} (hh : 1 ≤ h) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range (2 * h * M),
      CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / ((2 * h * M : ℕ) : ℝ))) = 0 := by
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : ℕ) : CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / ((2 * h * M : ℕ) : ℝ))) =
      (CircleMethod.stdExp (1 / (2 * (M : ℝ)))) ^ j := by
    rw [← CircleMethod.stdExp_nat_mul]; congr 1; push_cast; field_simp
  simp_rw [hterm]
  have hpowM : (CircleMethod.stdExp (1 / (2 * (M : ℝ)))) ^ M = -1 := by
    rw [← CircleMethod.stdExp_nat_mul, show (M : ℝ) * (1 / (2 * (M : ℝ))) = 1 / 2 by field_simp,
      CircleMethod.stdExp_half]
  have hne : CircleMethod.stdExp (1 / (2 * (M : ℝ))) - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, one_pow] at hpowM; norm_num at hpowM
  apply mul_right_cancel₀ hne
  rw [geom_sum_mul, zero_mul, show 2 * h * M = M * (2 * h) by ring, pow_mul, hpowM, pow_mul]
  norm_num

private lemma norm_expAvg_le_of_grid {K : ℕ} (hK : 1 ≤ K) (s : ℕ → ℝ) (h N m : ℕ)
    (hsum : ∑ j ∈ Finset.range K, CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / (K : ℝ))) = 0) :
    ‖expAvg s (h : ℝ) N m‖ ≤ 2 * Real.pi * (h : ℝ) / (K : ℝ) + 2 * ∑ j ∈ Finset.range K,
      |fractProp s 0 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) N m - (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [expAvg, Nat.cast_zero, inv_zero, zero_mul, norm_zero]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [expAvg]; rw [← sum_fractSlice_eq_sum_Icc hK s N m, Finset.mul_sum]
  set E := ∑ j ∈ Finset.range K, (N : ℂ)⁻¹ * ∑ n ∈ fractSlice s N m K j,
    (CircleMethod.stdExp ((h : ℝ) * s (n + m)) -
      CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / (K : ℝ))))
  set D := ∑ j ∈ Finset.range K,
    ((((fractSlice s N m K j).card : ℝ) / (N : ℝ) - 1 / (K : ℝ) : ℝ) : ℂ) *
      CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / (K : ℝ)))
  have hdecomp : (∑ j ∈ Finset.range K, (N : ℂ)⁻¹ * ∑ n ∈ fractSlice s N m K j,
      CircleMethod.stdExp ((h : ℝ) * s (n + m))) = E + D := by
    have hgrid : ∑ j ∈ Finset.range K,
        (((1 / (K : ℝ) : ℝ) : ℂ) * CircleMethod.stdExp ((h : ℝ) * ((j : ℝ) / (K : ℝ)))) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    dsimp only [E, D]; simp_rw [Complex.ofReal_sub, sub_mul]
    rw [Finset.sum_sub_distrib, hgrid, sub_zero, ← Finset.sum_add_distrib]
    congr 1; ext j; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  rw [hdecomp]; refine (norm_add_le E D).trans (add_le_add ?_ ?_)
  · have hsc := sum_fractSlice_eq_sum_Icc hK s N m fun _ ↦ 2 * Real.pi * (h : ℝ) / (K : ℝ)
    calc
      ‖E‖ ≤ ∑ j ∈ Finset.range K, (N : ℝ)⁻¹ * ∑ _ ∈ fractSlice s N m K j,
            (2 * Real.pi * (h : ℝ) / (K : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, norm_inv, Complex.norm_natCast]; gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ hn ↦
          norm_stdExp_sub_le_of_mem_fractSlice hn)
      _ = 2 * Real.pi * (h : ℝ) / (K : ℝ) := by
        rw [← Finset.mul_sum, hsc]; simp [inv_mul_cancel_left₀ hNpos.ne']
  · set d : ℕ → ℝ := fun j ↦ |((fractSublevel s N m K j).card : ℝ) / (N : ℝ) - (j : ℝ) / (K : ℝ)|
    have hslice_le (j : ℕ) :
        |((fractSlice s N m K j).card : ℝ) / (N : ℝ) - 1 / (K : ℝ)| ≤ d (j + 1) + d j := by
      have hcard : ((fractSlice s N m K j).card : ℝ) =
          ((fractSublevel s N m K (j + 1)).card : ℝ) - ((fractSublevel s N m K j).card : ℝ) := by
        simpa [fractSlice] using
          Finset.sum_sdiff_eq_sub (f := fun _ : ℕ ↦ (1 : ℝ)) (fractSublevel_mono s N m K j)
      rw [hcard, show (((fractSublevel s N m K (j + 1)).card : ℝ) -
            ((fractSublevel s N m K j).card : ℝ)) / (N : ℝ) - 1 / (K : ℝ) =
          (((fractSublevel s N m K (j + 1)).card : ℝ) / (N : ℝ) - ((j + 1 : ℕ) : ℝ) / (K : ℝ)) -
            (((fractSublevel s N m K j).card : ℝ) / (N : ℝ) - (j : ℝ) / (K : ℝ)) by
          push_cast; ring]; exact abs_sub _ _
    have hshift_sum : ∑ j ∈ Finset.range K, d j ≤ ∑ j ∈ Finset.range K, d (j + 1) := by
      linarith [Finset.sum_range_succ d K, Finset.sum_range_succ' d K,
        show d 0 = 0 by simp [d, fractSublevel], show 0 ≤ d K from abs_nonneg _]
    have hD : ‖D‖ ≤ ∑ j ∈ Finset.range K, (d (j + 1) + d j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, CircleMethod.norm_stdExp, mul_one]
      exact hslice_le j
    have heq_sub (j : ℕ) : d (j + 1) =
        |fractProp s 0 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) N m -
          (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)| := by simp [d, fractSublevel, fractProp]
    rw [Finset.sum_add_distrib] at hD; simp_rw [← heq_sub]; linarith

private lemma tendsto_iSup_stdExp_of_shift_discrepancy {ι : Type*} [Nonempty ι] {s : ℕ → ℝ}
    {σ : ι → ℕ} (hdisc : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |fractProp s a b N (σ i) - (b - a)|)
        Filter.atTop (nhds 0)) {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, ‖expAvg s (h : ℝ) N (σ i)‖) Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / ε)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl; linarith [hM, div_pos Real.two_pi_pos hε])
  set K := 2 * h * M; have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set F : ℕ → ℕ → ℝ := fun j N ↦
    ⨆ i : ι, |fractProp s 0 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) N (σ i) -
      (((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0)|
  have hs0 : Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range K, F j N) Filter.atTop (nhds 0) := by
    simpa [F] using tendsto_finsetSum (Finset.range K) fun j hj ↦
      hdisc 0 (((j + 1 : ℕ) : ℝ) / (K : ℝ)) le_rfl (div_pos (by positivity) hKpos)
        ((div_le_one hKpos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
  have hsum : Filter.Tendsto (fun N : ℕ ↦ 2 * ∑ j ∈ Finset.range K, F j N)
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hs0.const_mul 2
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbdd_exp : BddAbove (Set.range fun i : ι ↦ ‖expAvg s (h : ℝ) N (σ i)‖) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact norm_stdExp_avg_le_one s (h : ℝ) N (σ i)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_ciSup hbdd_exp i₀))]
  have hbound : (⨆ i : ι, ‖expAvg s (h : ℝ) N (σ i)‖) ≤
      2 * Real.pi * (h : ℝ) / (K : ℝ) + 2 * ∑ j ∈ Finset.range K, F j N := by
    refine ciSup_le fun i ↦
      (norm_expAvg_le_of_grid hK s h N (σ i) (sum_stdExp_grid_eq_zero hh hM1)).trans ?_
    gcongr with j; exact le_ciSup ⟨1 + |((j + 1 : ℕ) : ℝ) / (K : ℝ) - 0|, by
      rintro _ ⟨i', rfl⟩
      exact abs_div_card_filter_fract_Icc_sub_le (fun n ↦ s (n + σ i')) _ _ N⟩ i
  have hgrid_lt : 2 * Real.pi * (h : ℝ) / (K : ℝ) < ε / 2 := by
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show 2 * Real.pi * (h : ℝ) / (K : ℝ) = (2 * Real.pi / (M : ℝ)) / 2 by
      simp only [K]; push_cast; field_simp, div_lt_div_iff_of_pos_right zero_lt_two]
    exact (div_lt_iff₀ hMpos).mpr (((div_lt_iff₀ hε).mp hM).trans_eq (mul_comm _ _))
  have hN₀' := hN₀ N hN; rw [Real.dist_eq, sub_zero] at hN₀'
  linarith [le_abs_self (2 * ∑ j ∈ Finset.range K, F j N)]

private lemma fourier_unitAddCircle_coe_apply (k : ℤ) (x : ℝ) :
    @AddCircle.fourier (1 : ℝ) k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma integral_fourier_unitAddCircle_eq_zero {k : ℤ} (hk : k ≠ 0) :
    (∫ t : UnitAddCircle, @AddCircle.fourier (1 : ℝ) k t ∂AddCircle.haarAddCircle) = 0 := by
  simpa [AddCircle.fourierCoeff, AddCircle.fourier_zero, neg_eq_zero, hk] using
    congr_fun (AddCircle.fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)

private lemma norm_expAvg_int_eq_natAbs (s : ℕ → ℝ) (k : ℤ) (N m : ℕ) :
    ‖expAvg s (k : ℝ) N m‖ = ‖expAvg s (k.natAbs : ℝ) N m‖ := by
  rcases le_or_gt 0 k with hk | hk
  · rw [(congrArg Int.cast (Int.natAbs_of_nonneg hk)).symm.trans (Int.cast_natCast k.natAbs)]
  · have hcast : (k : ℝ) = -(k.natAbs : ℝ) :=
      (congrArg Int.cast (Int.eq_neg_natAbs_of_nonpos hk.le)).trans
        ((Int.cast_neg _).trans (congrArg Neg.neg (Int.cast_natCast k.natAbs)))
    dsimp only [expAvg]; rw [hcast, ← norm_star]; congr 1
    simp only [star_mul, star_inv₀, star_natCast, star_sum, CircleMethod.star_stdExp,
      neg_mul, neg_neg]; exact mul_comm _ _

private lemma hasShiftCircleLimit_of_tendsto_iSup_stdExp {ι : Type*} [Nonempty ι] {s : ℕ → ℝ}
    {σ : ι → ℕ} (hWeyl : ∀ h : ℕ, 1 ≤ h →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, ‖expAvg s (h : ℝ) N (σ i)‖) Filter.atTop (nhds 0))
    (f : C(UnitAddCircle, ℂ)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, circleDisc s f N (σ i)) Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›
  have hbdd (g : C(UnitAddCircle, ℂ)) (N : ℕ) :
      BddAbove (Set.range fun i : ι ↦ circleDisc s g N (σ i)) :=
    ⟨2 * ‖g‖, by rintro _ ⟨i, rfl⟩; exact circleDisc_le_two_norm s g N (σ i)⟩
  have hspan : ∀ {g : C(UnitAddCircle, ℂ)},
      g ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, circleDisc s g N (σ i)) Filter.atTop (nhds 0) := by
    intro g hg; refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩; rcases eq_or_ne k 0 with rfl | hk
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        simp [circleDisc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0),
          ciSup_const]
      · simp_rw [circleDisc, integral_fourier_unitAddCircle_eq_zero hk, sub_zero,
          fourier_unitAddCircle_coe_apply]
        change Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, ‖expAvg s (k : ℝ) N (σ i)‖) _ _
        simp_rw [norm_expAvg_int_eq_natAbs]; exact hWeyl k.natAbs (Int.natAbs_pos.mpr hk)
    · simp [circleDisc, ciSup_const]
    · intro g₁ g₂ _ _ ih₁ ih₂
      have hadd := ih₁.add ih₂; rw [add_zero] at hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun N ↦ (norm_nonneg _).trans (le_ciSup (hbdd (g₁ + g₂) N) i₀))
        fun N ↦ ciSup_le fun i ↦ (circleDisc_add_le s g₁ g₂ N (σ i)).trans
          (add_le_add (le_ciSup (hbdd g₁ N) i) (le_ciSup (hbdd g₂ N) i))
    · intro c g₁ _ ih₁
      have hsmul := ih₁.const_mul ‖c‖; rw [mul_zero] at hsmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmul
        (fun N ↦ (norm_nonneg _).trans (le_ciSup (hbdd (c • g₁) N) i₀)) fun N ↦ ciSup_le fun i ↦ ?_
      have hint : ∫ t : UnitAddCircle, (c • g₁) t ∂AddCircle.haarAddCircle =
          c * ∫ t : UnitAddCircle, g₁ t ∂AddCircle.haarAddCircle := by
        simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c g₁
      dsimp only [circleDisc]; rw [hint]
      simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (N : ℂ)⁻¹ c, mul_assoc, ← mul_sub, norm_mul]
      gcongr; exact le_ciSup (hbdd g₁ N) i
  rw [Metric.tendsto_atTop]; intro ε hε
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (@AddCircle.fourier (1 : ℝ))) :
      Set C(UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by positivity)
  rw [dist_eq_norm] at hfg
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan hg) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_ciSup (hbdd f N) i₀))]
  have hle : (⨆ i : ι, circleDisc s f N (σ i)) ≤
      2 * ‖f - g‖ + ⨆ i : ι, circleDisc s g N (σ i) := ciSup_le fun i ↦ by
    conv_lhs => rw [← sub_add_cancel f g]
    exact (circleDisc_add_le s (f - g) g N (σ i)).trans
      (add_le_add (circleDisc_le_two_norm s (f - g) N (σ i)) (le_ciSup (hbdd g N) i))
  have hN₀' := hN₀ N hN; rw [Real.dist_eq, sub_zero] at hN₀'
  linarith [le_abs_self (⨆ i : ι, circleDisc s g N (σ i))]

private noncomputable def periodicRamp (c r δ y : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - distInt (y - c)) / δ))

private lemma continuous_periodicRamp (c r δ : ℝ) : Continuous (periodicRamp c r δ) := by
  unfold periodicRamp; fun_prop

private lemma periodic_periodicRamp (c r δ : ℝ) : Function.Periodic (periodicRamp c r δ) 1 :=
  fun y ↦ by simp only [periodicRamp,
    show y + 1 - c = (y - c) + ((1 : ℤ) : ℝ) by push_cast; ring, distInt_add_intCast]

private lemma sum_periodicRamp_le_card_filter {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ)
    (s : ℕ → ℝ) (N m : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ (s (n + m)) ≤
      (((Finset.Icc 1 N).filter fun n ↦
        a ≤ Int.fract (s (n + m)) ∧ Int.fract (s (n + m)) ≤ b).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with hmem
  · simp only [Nat.cast_one, periodicRamp, max_le_iff, zero_le_one, min_le_left, and_self]
  · simp only [Nat.cast_zero]
    have hge : (b - a) / 2 - 2 * δ + δ ≤ distInt (s (n + m) - (a + b) / 2) := by
      by_contra! hlt; apply hmem
      have hd : distInt (Int.fract (s (n + m)) - (a + b) / 2) < (b - a) / 2 - δ := by
        rw [show Int.fract (s (n + m)) - (a + b) / 2 =
          (s (n + m) - (a + b) / 2) - (⌊s (n + m)⌋ : ℝ) by rw [Int.fract]; ring,
          distInt_sub_intCast]; linarith
      obtain ⟨t, ht⟩ := exists_int_distInt_eq (Int.fract (s (n + m)) - (a + b) / 2)
      rw [ht, abs_lt] at hd
      have hf0 := Int.fract_nonneg (s (n + m)); have hf1 := Int.fract_lt_one (s (n + m))
      have ht0 : t = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · linarith [show (t : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt']
        · linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast Int.add_one_le_iff.mpr hgt']
      subst ht0; simp only [Int.cast_zero, sub_zero] at hd; exact ⟨by linarith, by linarith⟩
    exact (max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))).le

private lemma sub_four_mul_le_integral_periodicRamp {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hδ : 0 < δ) (hδba : 4 * δ ≤ b - a) :
    b - a - 4 * δ ≤ ∫ x in (0 : ℝ)..1, periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ x := by
  set φ := periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ
  have hφ : Continuous φ := continuous_periodicRamp _ _ _
  have hu : 0 ≤ a + 2 * δ := by linarith
  have huv : a + 2 * δ ≤ b - 2 * δ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (b - 2 * δ)) (hφ.intervalIntegrable (b - 2 * δ) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable 0 (a + 2 * δ)) (hφ.intervalIntegrable (a + 2 * δ) (b - 2 * δ))]
  have I1 : 0 ≤ ∫ x in (0 : ℝ)..(a + 2 * δ), φ x :=
    intervalIntegral.integral_nonneg hu fun _ _ ↦ le_max_left 0 _
  have I3 : 0 ≤ ∫ x in (b - 2 * δ)..1, φ x :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ le_max_left 0 _
  have I2 : ∫ x in (a + 2 * δ)..(b - 2 * δ), φ x = (b - 2 * δ) - (a + 2 * δ) := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) ?_).trans (by simp)
    rw [Set.uIcc_of_le huv]; intro x hx; rw [Set.mem_Icc] at hx
    have hd : distInt (x - (a + b) / 2) ≤ (b - a) / 2 - 2 * δ :=
      (distInt_le_abs _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    simp [φ, periodicRamp, min_eq_left (by rw [le_div_iff₀ hδ]; linarith :
      1 ≤ ((b - a) / 2 - 2 * δ + δ - distInt (x - (a + b) / 2)) / δ)]
  linarith

private lemma eventually_forall_le_fractProp_of_periodic {ι : Type*} {s : ℕ → ℝ} {σ : ι → ℕ}
    (hper_lim : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, perDisc s f N (σ i)) Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, b - a - ε ≤ fractProp s a b N (σ i) := by
  set δ := min (ε / 8) ((b - a) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδba : 4 * δ ≤ b - a := by linarith [min_le_right (ε / 8) ((b - a) / 4)]
  have hδe : 4 * δ ≤ ε / 2 := by linarith [min_le_left (ε / 8) ((b - a) / 4)]
  set φ := periodicRamp ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ
  have hφ_cont : Continuous φ := continuous_periodicRamp _ _ _
  have hφ_per : Function.Periodic φ 1 := periodic_periodicRamp _ _ _
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hper_lim φ hφ_cont hφ_per) (ε / 2) (half_pos hε)
  rw [Filter.eventually_atTop]; refine ⟨max N₀ 1, fun N hN i ↦ ?_⟩
  have hN₀' := hN₀ N (le_of_max_le_left hN); rw [Real.dist_eq, sub_zero] at hN₀'
  have hbdd : BddAbove (Set.range fun j : ι ↦ perDisc s φ N (σ j)) :=
    ⟨2 * ‖liftPeriodic φ hφ_cont hφ_per‖, by
      rintro _ ⟨j, rfl⟩; dsimp only
      rw [← circleDisc_liftPeriodic_eq s hφ_cont hφ_per N (σ j)]
      exact circleDisc_le_two_norm s _ N (σ j)⟩
  have habs : perDisc s φ N (σ i) < ε / 2 :=
    (le_ciSup hbdd i).trans_lt ((le_abs_self _).trans_lt hN₀')
  have hsum : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, φ (s (n + σ i))) ≤ fractProp s a b N (σ i) := by
    dsimp only [fractProp]; rw [div_eq_inv_mul]; gcongr
    exact sum_periodicRamp_le_card_filter ha hb hδ s N (σ i)
  linarith [(abs_lt.mp habs).1, sub_four_mul_le_integral_periodicRamp ha hb hδ hδba]

private lemma tendsto_shift_discrepancy_of_forall_periodic {ι : Type*} [Nonempty ι] {s : ℕ → ℝ}
    {σ : ι → ℕ} (hper_lim : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, perDisc s f N (σ i)) Filter.atTop (nhds 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ i : ι, |fractProp s a b N (σ i) - (b - a)|)
      Filter.atTop (nhds 0) := by
  let ⟨i₀⟩ := ‹Nonempty ι›; rw [Metric.tendsto_atTop]; intro ε hε
  have hlow := eventually_forall_le_fractProp_of_periodic hper_lim ha hab hb (half_pos hε)
  set η := ε / 8; have hη : 0 < η := by positivity
  have hL : ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, a - 2 * η ≤ fractProp s 0 (a - η) N (σ i) := by
    rcases lt_or_ge η a with hlt | _
    · filter_upwards [eventually_forall_le_fractProp_of_periodic hper_lim
        le_rfl (sub_pos.mpr hlt) (by linarith) hη] with N hN i; linarith [hN i]
    · exact Filter.Eventually.of_forall fun N i ↦ by
        linarith [div_card_filter_fract_Icc_nonneg (fun n ↦ s (n + σ i)) 0 (a - η) N]
  have hR : ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, 1 - b - 2 * η ≤ fractProp s (b + η) 1 N (σ i) := by
    rcases lt_or_ge (b + η) 1 with hlt | _
    · filter_upwards [eventually_forall_le_fractProp_of_periodic hper_lim
        (by linarith) hlt le_rfl hη] with N hN i; linarith [hN i]
    · exact Filter.Eventually.of_forall fun N i ↦ by
        linarith [div_card_filter_fract_Icc_nonneg (fun n ↦ s (n + σ i)) (b + η) 1 N]
  have hhigh : ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, fractProp s a b N (σ i) ≤ b - a + ε / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hL, hR] with N hN1 hNL hNR i
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let S (u v : ℝ) := (Finset.Icc 1 N).filter fun n ↦
      u ≤ Int.fract (s (n + σ i)) ∧ Int.fract (s (n + σ i)) ≤ v
    set L := S 0 (a - η); set M := S a b; set R := S (b + η) 1
    have hLM : Disjoint L M := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hLR : Disjoint L R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hMR : Disjoint M R := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    have hcard : L.card + M.card + R.card ≤ N := by
      rw [← Finset.card_union_of_disjoint hLM,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hLR, hMR⟩)]
      exact (Finset.card_le_card (Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _))).trans_eq (by simp)
    have hsum : (L.card : ℝ) / (N : ℝ) + (M.card : ℝ) / (N : ℝ) + (R.card : ℝ) / (N : ℝ) ≤ 1 := by
      rw [← add_div, ← add_div, div_le_one hNpos]; exact_mod_cast hcard
    linarith [hNL i, hNR i, show η = ε / 8 from rfl]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlow.and hhigh); refine ⟨N₀, fun N hN ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun i : ι ↦ |fractProp s a b N (σ i) - (b - a)|) :=
    ⟨1 + |b - a|, by
      rintro _ ⟨i, rfl⟩; exact abs_div_card_filter_fract_Icc_sub_le (fun n ↦ s (n + σ i)) a b N⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_ciSup hbdd i₀))]
  have hle : (⨆ i : ι, |fractProp s a b N (σ i) - (b - a)|) ≤ ε / 2 := ciSup_le fun i ↦
    abs_sub_le_iff.mpr ⟨by linarith [(hN₀ N hN).2 i], by linarith [(hN₀ N hN).1 i]⟩
  linarith

/-! ### Petersen's uniform criterion for well-distribution modulo one -/

/-- Forward direction of Petersen's criterion: if $s : \mathbb{N} \to \mathbb{R}$ is
well-distributed modulo $1$, then $\lim_{N \to \infty} \sup_{m \in \mathbb{N}}
|N^{-1} \sum_{n=1}^N e(h s_{n+m})| = 0$ for every integer $h \ge 1$. -/
theorem IsWellDistributedModOne.tendsto_iSup_stdExp {s : ℕ → ℝ} (hs : IsWellDistributedModOne s)
    {h : ℕ} (hh : 1 ≤ h) : Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
      Filter.atTop (nhds 0) :=
  tendsto_iSup_stdExp_of_shift_discrepancy (σ := id) ((isWellDistributedModOne_iff s).mp hs) hh

/-- Converse of Petersen's criterion: if $\lim_{N \to \infty} \sup_{m \in \mathbb{N}}
|N^{-1} \sum_{n=1}^N e(h s_{n+m})| = 0$ for every $h \ge 1$, then $s$ is well-distributed. -/
theorem isWellDistributedModOne_of_tendsto_iSup_stdExp {s : ℕ → ℝ}
    (hWeyl : ∀ h : ℕ, 1 ≤ h → Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
      Filter.atTop (nhds 0)) : IsWellDistributedModOne s := by
  rw [isWellDistributedModOne_iff]; intro a b ha hab hb
  refine tendsto_shift_discrepancy_of_forall_periodic (σ := id) (fun f hf hper ↦ ?_) ha hab hb
  have h := hasShiftCircleLimit_of_tendsto_iSup_stdExp (σ := id) hWeyl (liftPeriodic f hf hper)
  simp_rw [id_eq, circleDisc_liftPeriodic_eq s hf hper] at h; exact h

/-- Petersen's uniform Weyl criterion: $s : \mathbb{N} \to \mathbb{R}$ is well-distributed modulo
$1$ if and only if $\lim_{N \to \infty} \sup_{m \in \mathbb{N}}
|N^{-1} \sum_{n=1}^N e(h s_{n+m})| = 0$ for every integer $h \ge 1$. -/
theorem isWellDistributedModOne_iff_tendsto_iSup_stdExp (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
      Filter.atTop (nhds 0) :=
  ⟨fun hs _ hh ↦ hs.tendsto_iSup_stdExp hh, isWellDistributedModOne_of_tendsto_iSup_stdExp⟩

/-- Nonzero-integer frequency form of Petersen's criterion for well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_tendsto_iSup_stdExp_int (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ h : ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m))‖)
      Filter.atTop (nhds 0) := by
  rw [isWellDistributedModOne_iff_tendsto_iSup_stdExp]
  refine ⟨fun hpos h hh ↦ ?_, fun hint h hh ↦ ?_⟩
  · have heq (N m : ℕ) := norm_expAvg_int_eq_natAbs s h N m
    dsimp only [expAvg] at heq; simp_rw [heq]; exact hpos h.natAbs (Int.natAbs_pos.mpr hh)
  · simpa only [Int.cast_natCast] using hint (h : ℤ) (by omega)

/-- Positive-shift variant of Petersen's criterion ($m \ge 1$). -/
theorem isWellDistributedModOne_iff_tendsto_iSup_pos_stdExp (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ h : ℕ, 1 ≤ h →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : {m : ℕ // 1 ≤ m},
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s (n + m.val))‖)
        Filter.atTop (nhds 0) := by
  rw [← isWellDistributedModOne_shift_iff 1, isWellDistributedModOne_iff_tendsto_iSup_stdExp]
  let e : ℕ ≃ {m : ℕ // 1 ≤ m} :=
    ⟨fun k ↦ ⟨k + 1, Nat.le_add_left 1 k⟩, fun m ↦ m.val - 1, fun _ ↦ rfl,
      fun ⟨m, hm⟩ ↦ Subtype.ext (Nat.sub_add_cancel hm)⟩
  have heq (h N : ℕ) : (⨆ k : ℕ, ‖expAvg s (h : ℝ) N (k + 1)‖) =
      ⨆ m : {m : ℕ // 1 ≤ m}, ‖expAvg s (h : ℝ) N m.val‖ := by
    rw [← e.iSup_comp]; exact iSup_congr fun k ↦ rfl
  dsimp only [expAvg] at heq
  simp_rw [show ∀ n k : ℕ, n + k + 1 = n + (k + 1) by omega, heq]

/-- Continuous-observable characterization on `UnitAddCircle` for well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_forall_continuousMap (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ f : C(UnitAddCircle, ℂ),
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (s (n + m))) -
          ∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle‖) Filter.atTop (nhds 0) := by
  rw [isWellDistributedModOne_iff_tendsto_iSup_stdExp]
  refine ⟨fun hWeyl f ↦ hasShiftCircleLimit_of_tendsto_iSup_stdExp (σ := id) hWeyl f,
    fun hcont h hh ↦ ?_⟩
  have hk : (h : ℤ) ≠ 0 := by omega
  simpa only [integral_fourier_unitAddCircle_eq_zero hk, sub_zero,
    fourier_unitAddCircle_coe_apply, Int.cast_natCast] using hcont (@AddCircle.fourier (1 : ℝ)
        (h : ℤ))

/-- Continuous $1$-periodic characterization of well-distribution modulo $1$. -/
theorem isWellDistributedModOne_iff_forall_periodic (s : ℕ → ℝ) :
    IsWellDistributedModOne s ↔ ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (fun N : ℕ ↦ ⨆ m : ℕ,
        |(N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, f (s (n + m))) - ∫ x in (0 : ℝ)..1, f x|)
        Filter.atTop (nhds 0) :=
  ⟨fun hs f hf hper ↦ by
    have h := (isWellDistributedModOne_iff_forall_continuousMap s).mp hs (liftPeriodic f hf hper)
    simp_rw [← circleDisc_liftPeriodic_eq s hf hper]; exact h,
    fun hper_lim ↦ (isWellDistributedModOne_iff s).mpr fun _ _ ha hab hb ↦
      tendsto_shift_discrepancy_of_forall_periodic (σ := id) hper_lim ha hab hb⟩

/-! ### Classical Weyl's criterion for equidistribution modulo one -/

private lemma unit_circleDisc_tendsto {s : ℕ → ℝ} (hWeyl : ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
    (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
    Filter.atTop (nhds 0)) (f : C(UnitAddCircle, ℂ)) :
    Filter.Tendsto (fun N : ℕ ↦ circleDisc s f N 0) Filter.atTop (nhds 0) := by
  simpa only [ciSup_const] using hasShiftCircleLimit_of_tendsto_iSup_stdExp (ι := Unit)
    (σ := fun _ ↦ 0) (fun k hk ↦ by dsimp only [expAvg]; simpa only [Nat.add_zero, ciSup_const,
      ← tendsto_zero_iff_norm_tendsto_zero] using hWeyl k hk) f

private lemma isEquidistributedModOne_of_perDisc {s : ℕ → ℝ}
    (hper_lim : ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (fun N : ℕ ↦ perDisc s f N 0) Filter.atTop (nhds 0)) :
    IsEquidistributedModOne s := by
  rw [isEquidistributedModOne_iff]; intro a b ha hab hb; rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdisc := tendsto_shift_discrepancy_of_forall_periodic (ι := Unit) (σ := fun _ ↦ 0)
    (fun f hf hper ↦ by simpa only [ciSup_const] using hper_lim f hf hper) ha hab hb
  dsimp only [fractProp] at hdisc
  simpa only [Nat.add_zero, ciSup_const, Real.norm_eq_abs] using hdisc

/-- Forward direction of Weyl's criterion: if $s : \mathbb{N} \to \mathbb{R}$ is equidistributed
modulo $1$, then $\lim_{N \to \infty} N^{-1} \sum_{n=1}^N e(h s_n) = 0$ for every $h \ge 1$. -/
theorem IsEquidistributedModOne.tendsto_stdExp {s : ℕ → ℝ} (hs : IsEquidistributedModOne s)
    {h : ℕ} (hh : 1 ≤ h) : Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 := tendsto_iSup_stdExp_of_shift_discrepancy (ι := Unit) (σ := fun _ ↦ 0)
    (fun a b ha hab hb ↦ by
      dsimp only [fractProp]; simpa only [Nat.add_zero, ciSup_const, ← Real.norm_eq_abs,
        ← tendsto_iff_norm_sub_tendsto_zero] using
        (isEquidistributedModOne_iff s).mp hs a b ha hab hb) hh
  dsimp only [expAvg] at h0; simpa only [Nat.add_zero, ciSup_const] using h0

/-- Converse of Weyl's criterion: if $\lim_{N \to \infty} N^{-1} \sum_{n=1}^N e(h s_n) = 0$ for
every integer $h \ge 1$, then $s$ is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_of_tendsto_stdExp {s : ℕ → ℝ}
    (hWeyl : ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
      Filter.atTop (nhds 0)) : IsEquidistributedModOne s :=
  isEquidistributedModOne_of_perDisc fun f hf hper ↦ by
    simpa only [circleDisc_liftPeriodic_eq s hf hper _ 0] using
      unit_circleDisc_tendsto hWeyl (liftPeriodic f hf hper)

/-- Weyl's criterion for equidistribution modulo $1$: $s : \mathbb{N} \to \mathbb{R}$ is
equidistributed modulo $1$ if and only if $\lim_{N \to \infty} N^{-1} \sum_{n=1}^N e(h s_n) = 0$
for every integer $h \ge 1$. -/
theorem isEquidistributedModOne_iff_tendsto_stdExp (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ h : ℕ, 1 ≤ h → Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
      Filter.atTop (nhds 0) :=
  ⟨fun hs _ hh ↦ hs.tendsto_stdExp hh, isEquidistributedModOne_of_tendsto_stdExp⟩

/-- Nonzero-integer frequency form of Weyl's criterion for equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_tendsto_stdExp_int (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * s n))
      Filter.atTop (nhds 0) := by
  rw [isEquidistributedModOne_iff_tendsto_stdExp]
  refine ⟨fun hpos h hh ↦ ?_, fun hint h hh ↦ ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq (N : ℕ) := norm_expAvg_int_eq_natAbs s h N 0
    dsimp only [expAvg] at heq; simp_rw [Nat.add_zero] at heq
    simp_rw [heq, ← tendsto_zero_iff_norm_tendsto_zero]; exact hpos h.natAbs (Int.natAbs_pos.mpr hh)
  · simpa only [Int.cast_natCast] using hint (h : ℤ) (by omega)

/-- Continuous-observable characterization on `UnitAddCircle` for equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_forall_continuousMap (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ f : C(UnitAddCircle, ℂ),
      Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n))
        Filter.atTop (nhds (∫ t : UnitAddCircle, f t ∂AddCircle.haarAddCircle)) := by
  rw [isEquidistributedModOne_iff_tendsto_stdExp]
  refine ⟨fun hWeyl f ↦ ?_, fun hcont h hh ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := unit_circleDisc_tendsto hWeyl f
    dsimp only [circleDisc] at h0; simpa only [Nat.add_zero] using h0
  · have hk : (h : ℤ) ≠ 0 := by omega
    simpa only [integral_fourier_unitAddCircle_eq_zero hk, fourier_unitAddCircle_coe_apply,
      Int.cast_natCast] using hcont (@AddCircle.fourier (1 : ℝ) (h : ℤ))

/-- Continuous $1$-periodic characterization of equidistribution modulo $1$. -/
theorem isEquidistributedModOne_iff_forall_periodic (s : ℕ → ℝ) :
    IsEquidistributedModOne s ↔ ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (s n))
        Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) :=
  ⟨fun hs f hf hper ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [Real.norm_eq_abs]
    convert tendsto_iff_norm_sub_tendsto_zero.mp
      ((isEquidistributedModOne_iff_forall_continuousMap s).mp hs (liftPeriodic f hf hper))
      using 2 with N
    exact (circleDisc_liftPeriodic_eq s hf hper N 0).symm,
    fun hper_lim ↦ isEquidistributedModOne_of_perDisc fun f hf hper ↦ by
      dsimp only [perDisc]; simpa only [Nat.add_zero, ← Real.norm_eq_abs,
        ← tendsto_iff_norm_sub_tendsto_zero] using hper_lim f hf hper⟩

/-! ### Symmetry permanence and arithmetic-progression synthesis -/

private lemma norm_stdExp_avg_add_const (s : ℕ → ℝ) (c h : ℝ) (N m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * (s (n + m) + c))‖ =
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + m))‖ := by
  rw [show (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * (s (n + m) + c)) =
      CircleMethod.stdExp (h * c) *
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (h * s (n + m))) by
    simp_rw [mul_add, CircleMethod.stdExp_add, ← Finset.sum_mul]; ring,
    norm_mul, CircleMethod.norm_stdExp, one_mul]

/-- Translating by $c \in \mathbb{R}$ preserves well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.add_const {s : ℕ → ℝ} (hs : IsWellDistributedModOne s) (c : ℝ) :
    IsWellDistributedModOne (fun n ↦ s n + c) :=
  (isWellDistributedModOne_iff_tendsto_iSup_stdExp _).mpr fun _ hh ↦ by
    simp_rw [norm_stdExp_avg_add_const]; exact hs.tendsto_iSup_stdExp hh

/-- Well-distribution modulo $1$ is invariant under adding any constant $c \in \mathbb{R}$. -/
theorem isWellDistributedModOne_add_const_iff (s : ℕ → ℝ) (c : ℝ) :
    IsWellDistributedModOne (fun n ↦ s n + c) ↔ IsWellDistributedModOne s :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Translating by $c \in \mathbb{R}$ preserves equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.add_const {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) (c : ℝ) :
    IsEquidistributedModOne (fun n ↦ s n + c) :=
  (isEquidistributedModOne_iff_tendsto_stdExp _).mpr fun h hh ↦ by
    have heq (N : ℕ) := norm_stdExp_avg_add_const s c (h : ℝ) N 0
    simp_rw [Nat.add_zero] at heq
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [heq, ← tendsto_zero_iff_norm_tendsto_zero]; exact hs.tendsto_stdExp hh

/-- Equidistribution modulo $1$ is invariant under adding any constant $c \in \mathbb{R}$. -/
theorem isEquidistributedModOne_add_const_iff (s : ℕ → ℝ) (c : ℝ) :
    IsEquidistributedModOne (fun n ↦ s n + c) ↔ IsEquidistributedModOne s :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Negating a sequence well-distributed modulo $1$ preserves well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.neg {s : ℕ → ℝ} (hs : IsWellDistributedModOne s) :
    IsWellDistributedModOne (fun n ↦ -s n) :=
  (isWellDistributedModOne_iff_tendsto_iSup_stdExp_int _).mpr fun h hh ↦ by
    simpa only [Int.cast_neg, neg_mul, mul_neg] using
      (isWellDistributedModOne_iff_tendsto_iSup_stdExp_int s).mp hs (-h) (neg_ne_zero.mpr hh)

/-- Well-distribution modulo $1$ is invariant under pointwise negation. -/
theorem isWellDistributedModOne_neg_iff (s : ℕ → ℝ) :
    IsWellDistributedModOne (fun n ↦ -s n) ↔ IsWellDistributedModOne s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Negating a sequence equidistributed modulo $1$ preserves equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.neg {s : ℕ → ℝ} (hs : IsEquidistributedModOne s) :
    IsEquidistributedModOne (fun n ↦ -s n) :=
  (isEquidistributedModOne_iff_tendsto_stdExp_int _).mpr fun h hh ↦ by
    simpa only [Int.cast_neg, neg_mul, mul_neg] using
      (isEquidistributedModOne_iff_tendsto_stdExp_int s).mp hs (-h) (neg_ne_zero.mpr hh)

/-- Equidistribution modulo $1$ is invariant under pointwise negation. -/
theorem isEquidistributedModOne_neg_iff (s : ℕ → ℝ) :
    IsEquidistributedModOne (fun n ↦ -s n) ↔ IsEquidistributedModOne s :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Scaling by $k \in \mathbb{Z} \setminus \{0\}$ preserves well-distribution modulo $1$. -/
theorem IsWellDistributedModOne.int_mul {s : ℕ → ℝ} (hs : IsWellDistributedModOne s)
    {k : ℤ} (hk : k ≠ 0) : IsWellDistributedModOne (fun n ↦ (k : ℝ) * s n) :=
  (isWellDistributedModOne_iff_tendsto_iSup_stdExp_int _).mpr fun h hh ↦ by
    simpa only [Int.cast_mul, mul_assoc] using
      (isWellDistributedModOne_iff_tendsto_iSup_stdExp_int s).mp hs (h * k) (mul_ne_zero hh hk)

/-- Scaling by $k \in \mathbb{Z} \setminus \{0\}$ preserves equidistribution modulo $1$. -/
theorem IsEquidistributedModOne.int_mul {s : ℕ → ℝ} (hs : IsEquidistributedModOne s)
    {k : ℤ} (hk : k ≠ 0) : IsEquidistributedModOne (fun n ↦ (k : ℝ) * s n) :=
  (isEquidistributedModOne_iff_tendsto_stdExp_int _).mpr fun h hh ↦ by
    simpa only [Int.cast_mul, mul_assoc] using
      (isEquidistributedModOne_iff_tendsto_stdExp_int s).mp hs (h * k) (mul_ne_zero hh hk)

private lemma sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ j ∈ Finset.range N, f (j + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]

private lemma norm_sum_range_shift_sub_le {u : ℕ → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (L d : ℕ) :
    ‖(∑ j ∈ Finset.range L, u (j + d)) - ∑ j ∈ Finset.range L, u j‖ ≤ 2 * (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := Finset.sum_range_succ' (fun j ↦ u (j + d)) L
    have h2 := Finset.sum_range_succ (fun j ↦ u (j + d)) L
    simp only [Nat.zero_add, show ∀ j, j + 1 + d = j + (d + 1) by omega] at h1; rw [h1] at h2
    have hstep : (∑ j ∈ Finset.range L, u (j + (d + 1))) - ∑ j ∈ Finset.range L, u (j + d) =
        u (L + d) - u d := sub_eq_of_eq_add' (by rw [eq_sub_of_add_eq h2]; abel)
    calc ‖(∑ j ∈ Finset.range L, u (j + (d + 1))) - ∑ j ∈ Finset.range L, u j‖
      _ = ‖(u (L + d) - u d) + ((∑ j ∈ Finset.range L, u (j + d)) - ∑ j ∈ Finset.range L, u j)‖ :=
        by rw [← hstep]; congr 1; abel
      _ ≤ (1 + 1) + 2 * (d : ℝ) := (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hu _) (hu _))) ih)
      _ = 2 * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma norm_avg_le_arithProg_avg {g : ℕ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (m : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (n + m)‖ ≤
      (M : ℝ)⁻¹ * (∑ r ∈ Finset.range M,
        ‖((N / M : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 (N / M), g (M * (k + (m + 1) / M) + r)‖) +
        3 * (M : ℝ) / (N : ℝ) := by
  set Q := N / M; set ℓ := (m + 1) / M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr ((Nat.le_div_iff_mul_le hM).mpr (by omega))
  have hMQ_le : (M : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N M
  have hsplit : ∑ n ∈ Finset.Icc 1 N, g (n + m) =
      (∑ j ∈ Finset.range (M * Q), g (j + (m + 1))) +
        ∑ t ∈ Finset.range (N % M), g (M * Q + t + (m + 1)) := by
    rw [sum_Icc_one_eq_sum_range]; simp_rw [show ∀ j : ℕ, j + 1 + m = j + (m + 1) by omega]
    conv_lhs => rw [← Nat.div_add_mod N M]
    exact Finset.sum_range_add (fun j ↦ g (j + (m + 1))) (M * Q) (N % M)
  have hrem : ‖∑ t ∈ Finset.range (N % M), g (M * Q + t + (m + 1))‖ ≤ (M : ℝ) :=
    (norm_sum_le _ _).trans (((Finset.sum_le_sum fun _ _ ↦ hg _).trans_eq (by simp)).trans
      (Nat.cast_le.mpr (Nat.mod_lt N hM).le))
  set d := M * (ℓ + 1) - (m + 1)
  have hmd : m + 1 ≤ M * (ℓ + 1) ∧ d ≤ M := by
    have := Nat.div_add_mod (m + 1) M; have := Nat.mod_lt (m + 1) hM
    dsimp [d, ℓ]; rw [Nat.mul_succ]; omega
  have hd_le : (d : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmd.2
  have hshift : ‖(∑ j ∈ Finset.range (M * Q), g (j + M * (ℓ + 1))) -
      ∑ j ∈ Finset.range (M * Q), g (j + (m + 1))‖ ≤ 2 * (M : ℝ) := by
    have h1 := norm_sum_range_shift_sub_le (u := fun j ↦ g (j + (m + 1))) (fun _ ↦ hg _) (M * Q) d
    simp_rw [show ∀ j : ℕ, j + d + (m + 1) = j + M * (ℓ + 1) by omega] at h1
    exact h1.trans (by gcongr)
  have hmul (P : ℕ) (f : ℕ → ℂ) : ∑ t ∈ Finset.range (M * P), f t =
      ∑ q ∈ Finset.range P, ∑ r ∈ Finset.range M, f (M * q + r) := by
    induction P with
    | zero => simp
    | succ P ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hblock : ∑ j ∈ Finset.range (M * Q), g (j + M * (ℓ + 1)) =
      ∑ r ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 Q, g (M * (k + ℓ) + r) := by
    rw [hmul, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
  set A := ∑ r ∈ Finset.range M, ‖∑ k ∈ Finset.Icc 1 Q, g (M * (k + ℓ) + r)‖
  have htotal : ‖∑ n ∈ Finset.Icc 1 N, g (n + m)‖ ≤ A + 3 * (M : ℝ) := by
    set S₁ := ∑ j ∈ Finset.range (M * Q), g (j + M * (ℓ + 1))
    set S₂ := ∑ j ∈ Finset.range (M * Q), g (j + (m + 1))
    set S₃ := ∑ t ∈ Finset.range (N % M), g (M * Q + t + (m + 1))
    rw [show ∑ n ∈ Finset.Icc 1 N, g (n + m) = S₁ - (S₁ - S₂) + S₃ by rw [hsplit]; abel]
    linarith [(norm_add_le (S₁ - (S₁ - S₂)) S₃).trans (add_le_add_left (norm_sub_le _ _) _),
      show ‖S₁‖ ≤ A from hblock ▸ norm_sum_le _ _]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, g (n + m)‖
    _ ≤ (N : ℝ)⁻¹ * (A + 3 * (M : ℝ)) := by gcongr
    _ = (N : ℝ)⁻¹ * A + 3 * (M : ℝ) / (N : ℝ) := by ring
    _ ≤ ((M : ℝ) * (Q : ℝ))⁻¹ * A + 3 * (M : ℝ) / (N : ℝ) := by
      have : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; gcongr
    _ = (M : ℝ)⁻¹ * (∑ r ∈ Finset.range M,
          ‖(Q : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 Q, g (M * (k + ℓ) + r)‖) + 3 * (M : ℝ) / (N : ℝ) := by
      dsimp only [A]; rw [mul_inv, mul_assoc, Finset.mul_sum]
      congr 2; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]

private lemma tendsto_div_const_atTop {M : ℕ} (hM : 1 ≤ M) :
    Filter.Tendsto (fun N : ℕ ↦ N / M) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B * M, fun _ hN ↦ (Nat.le_div_iff_mul_le hM).mpr hN⟩

private lemma tendsto_const_div_nat (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / (N : ℝ)) Filter.atTop (nhds 0) := by
  simpa only [mul_one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul c

/-- Arithmetic-progression synthesis for well-distribution modulo $1$: if $M \ge 1$ and every
residue-class subsequence $k \mapsto s(Mk + r)$ ($0 \le r < M$) is well-distributed modulo $1$,
then $s$ itself is well-distributed modulo $1$. -/
theorem isWellDistributedModOne_of_arithProg {s : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hprog : ∀ r < M, IsWellDistributedModOne (fun k ↦ s (M * k + r))) :
    IsWellDistributedModOne s := by
  rw [isWellDistributedModOne_iff_tendsto_iSup_stdExp]; intro h hh
  have hsum : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range M,
      ⨆ ℓ : ℕ, ‖expAvg (fun k ↦ s (M * k + r)) (h : ℝ) (N / M) ℓ‖) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun r hr ↦
      ((hprog r (Finset.mem_range.mp hr)).tendsto_iSup_stdExp hh).comp (tendsto_div_const_atTop hM)
  have hrhs := (hsum.const_mul (M : ℝ)⁻¹).add (tendsto_const_div_nat (3 * (M : ℝ)))
  simp only [mul_zero, add_zero] at hrhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun N ↦ iSup_norm_stdExp_avg_nonneg s h N) ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hMN
  refine ciSup_le fun m ↦ (norm_avg_le_arithProg_avg
    (g := fun x ↦ CircleMethod.stdExp ((h : ℝ) * s x))
    (fun _ ↦ (CircleMethod.norm_stdExp _).le) hM hMN m).trans ?_
  gcongr with r; exact norm_stdExp_avg_le_iSup (fun k ↦ s (M * k + r)) h (N / M) ((m + 1) / M)

/-- Arithmetic-progression synthesis for equidistribution modulo $1$: if $M \ge 1$ and every
residue-class subsequence $k \mapsto s(Mk + r)$ ($0 \le r < M$) is equidistributed modulo $1$,
then $s$ itself is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_of_arithProg {s : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hprog : ∀ r < M, IsEquidistributedModOne (fun k ↦ s (M * k + r))) :
    IsEquidistributedModOne s := by
  rw [isEquidistributedModOne_iff_tendsto_stdExp]; intro h hh
  rw [tendsto_zero_iff_norm_tendsto_zero]; set ℓ₀ := 1 / M
  have hsum : Filter.Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range M,
      ‖expAvg (fun k ↦ s (M * k + r)) (h : ℝ) (N / M) ℓ₀‖) Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun r hr ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp
        (((hprog r (Finset.mem_range.mp hr)).shift ℓ₀).tendsto_stdExp hh)).comp
        (tendsto_div_const_atTop hM)
  have hrhs := (hsum.const_mul (M : ℝ)⁻¹).add (tendsto_const_div_nat (3 * (M : ℝ)))
  simp only [mul_zero, add_zero] at hrhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop M] with N hMN
  simpa only [Nat.add_zero] using
    norm_avg_le_arithProg_avg (g := fun x ↦ CircleMethod.stdExp ((h : ℝ) * s x))
      (fun _ ↦ (CircleMethod.norm_stdExp _).le) hM hMN 0

end Real
