/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleGridIsometry
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Uniform integrability estimate for realized quadratic variation

The identity for the squared increments has a fixed terminal term and a
predictable left sum bounded in L² uniformly across deterministic partitions.
Only the original compensated-square martingale supplies the variance.
-/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.Levy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} {v : ℝ}

/-- Sums each process value times its following grid increment. -/
def leftSum (t : ℕ → ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, U (t k) ω * (U (t (k + 1)) ω - U (t k) ω)

/-- Sums the squares of the first specified number of process increments. -/
def squareSum (t : ℕ → ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (U (t (k + 1)) ω - U (t k) ω) ^ 2

theorem squareSum_eq (t : ℕ → ℝ≥0) (U : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    squareSum t U n ω = U (t n) ω ^ 2 - U (t 0) ω ^ 2 - 2 * leftSum t U n ω := by
  induction n with
  | zero => simp [squareSum, leftSum]
  | succ k ih =>
    simp only [squareSum, leftSum, sum_range_succ] at ih ⊢
    linarith only [ih,
      show
        (U (t (k + 1)) ω - U (t k) ω) ^ 2 =
          U (t (k + 1)) ω ^ 2 - U (t k) ω ^ 2 -
            2 * (U (t k) ω * (U (t (k + 1)) ω - U (t k) ω))
        by ring]

theorem variance_integral (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (h0 : U 0 =ᵐ[P] 0)
    (r : ℝ≥0) : (∫ ω, (U r ω) ^ 2 ∂P) = v * (r : ℝ) := by
  have h2 :=
    AppendixB.Path.native_martingale_memLp_two_of_square_compensator (B := fun r _ =>
      v * (r : ℝ)) hU hQ (fun _ => integrable_const _) r
  have e := hQ.setIntegral_eq (i := 0) (j := r) (bot_le : (0 : ℝ≥0) ≤ r) MeasurableSet.univ
  have hz : (fun ω => (U 0 ω) ^ 2 - v * (0 : ℝ)) =ᵐ[P] 0 := by
    filter_upwards [h0] with ω h
    simp only [Pi.zero_apply] at h ⊢
    simp [h]
  simp only [Measure.restrict_univ, NNReal.coe_zero] at e
  rw [integral_congr_ae hz] at e
  simp only [Pi.zero_apply, integral_zero, integral_sub h2.integrable_sq (integrable_const _),
    integral_const, probReal_univ, one_smul] at e
  linarith

omit [IsProbabilityMeasure P] in
private theorem integrable_sq_of_approximations {g : Ω → ℝ} {f : ℕ → Ω → ℝ}
    (gm : Measurable g) (fm : ∀ n, Measurable (f n))
    (hf : ∀ n, Integrable (fun ω => (f n ω) ^ 2) P)
    (hl : ∀ ω, Tendsto (f · ω) atTop (𝓝 (g ω))) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, (∫ ω, (f n ω) ^ 2 ∂P) ≤ C) : MemLp g 2 P ∧ (∫ ω, (g ω) ^ 2 ∂P) ≤ C := by
  let a (n : ℕ) (ω : Ω) := ENNReal.ofReal ((f n ω) ^ 2)
  have ha (n : ℕ) : Measurable (a n) := ENNReal.measurable_ofReal.comp ((fm n).pow_const 2)
  have l (ω : Ω) : liminf (a · ω) atTop = ENNReal.ofReal ((g ω) ^ 2) :=
    ((ENNReal.continuous_ofReal.tendsto _).comp ((hl ω).pow 2)).liminf_eq
  have b (n : ℕ) : (∫⁻ ω, a n ω ∂P) ≤ ENNReal.ofReal C := by
    dsimp only [a]
    rw [←
      ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all P (fun ω => sq_nonneg (f n ω)))]
    exact ENNReal.ofReal_le_ofReal (hc n)
  have b' : (∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2) ∂P) ≤ ENNReal.ofReal C := by
    have fat := lintegral_liminf_le (μ := P) (u := atTop) ha
    simp_rw [l] at fat
    exact fat.trans (liminf_le_of_frequently_le' (Frequently.of_forall b))
  have gi : Integrable (fun ω => (g ω) ^ 2) P :=
    ⟨(gm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all P (fun ω => sq_nonneg (g ω)))).2
        (b'.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq gm.aestronglyMeasurable).2 gi, ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal gi (ae_of_all P (fun ω => sq_nonneg (g ω))),
    ENNReal.ofReal_le_ofReal_iff hC] at b'

/-- The unbounded predictable multiplier is the actual value of the martingale
at the left node. Truncating each multiplier permits the native bounded-row
isometry, and Fatou removes the truncation. -/
theorem leftSum_energy (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (h0 : U 0 =ᵐ[P] 0)
    (hv : 0 ≤ v) (t : ℕ → ℝ≥0) (tm : Monotone t) (n : ℕ) :
    MemLp (leftSum t U n) 2 P ∧ (∫ ω, (leftSum t U n ω) ^ 2 ∂P) ≤ (v * (t n : ℝ)) ^ 2 := by
  classical
  let a (R k : ℕ) (ω : Ω) := if ‖U (t k) ω‖ ≤ (R : ℝ) then U (t k) ω else 0
  let f (R : ℕ) (ω : Ω) := ∑ k ∈ range n, a R k ω * (U (t (k + 1)) ω - U (t k) ω)
  have am (R k : ℕ) : StronglyMeasurable[F (t k)] (a R k) := by
    let : MeasurableSpace Ω := F (t k)
    exact
      (Measurable.ite
          (measurableSet_le (hU.stronglyMeasurable _).measurable.norm measurable_const)
          (hU.stronglyMeasurable _).measurable measurable_const).stronglyMeasurable
  have cap (R k : ℕ) (ω : Ω) : ‖a R k ω‖ ≤ (R : ℝ) := by
    dsimp only [a]; split_ifs with h
    · exact h
    · simp
  have sq (R k : ℕ) (ω : Ω) : (a R k ω) ^ 2 ≤ (U (t k) ω) ^ 2 := by
    dsimp only [a]; split_ifs
    · exact le_rfl
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (U (t k) ω)
  have h2 (r : ℝ≥0) :=
    AppendixB.Path.native_martingale_memLp_two_of_square_compensator (B := fun r _ =>
      v * (r : ℝ)) hU hQ (fun _ => integrable_const _) r
  have ism (R : ℕ) :=
    AppendixB.Path.native_martingale_grid_isometry (ι := Unit) (M := fun _ => U) (B :=
      fun _ _ r _ => v * (r : ℝ)) (fun _ => hU) (fun _ _ => by simpa only [pow_two] using hQ)
      (fun _ _ _ => integrable_const _) t tm (fun k _ => a R k) R (Nat.cast_nonneg _)
      (fun k _ => am R k) (fun k _ => cap R k) n
  simp only [AppendixB.Path.nativeAdaptedCurrent, AppendixB.Path.nativeAdaptedCell,
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, Pi.sub_apply] at ism
  have fm (R : ℕ) : Measurable (f R) :=
    Finset.measurable_fun_sum _ fun k _ =>
      ((am R k).mono (F.le _)).measurable.mul
        (((hU.stronglyMeasurable _).mono (F.le _)).measurable.sub
          ((hU.stronglyMeasurable _).mono (F.le _)).measurable)
  have gm : Measurable (leftSum t U n) :=
    Finset.measurable_fun_sum _ fun _ _ =>
      ((hU.stronglyMeasurable _).mono (F.le _)).measurable.mul
        (((hU.stronglyMeasurable _).mono (F.le _)).measurable.sub
          ((hU.stronglyMeasurable _).mono (F.le _)).measurable)
  have fi (R : ℕ) : Integrable (fun ω => (f R ω) ^ 2) P := by
    simpa only [AppendixB.Path.nativeAdaptedCurrent, AppendixB.Path.nativeAdaptedCell,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, Pi.sub_apply, f] using
      (ism R).1.integrable_sq
  apply integrable_sq_of_approximations (f := f) gm fm fi _ (sq_nonneg _)
  · intro R
    calc
      (∫ ω, (f R ω) ^ 2 ∂P) = _ := (ism R).2
      _ ≤ ∑ k ∈ range n, (v * (t (k + 1) : ℝ) - v * (t k : ℝ)) * (v * (t n : ℝ)) := by
        apply sum_le_sum
        intro k hk
        let c := v * (t (k + 1) : ℝ) - v * (t k : ℝ)
        have hc : 0 ≤ c := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (tm k.le_succ) hv)
        have ai : Integrable (fun ω => (a R k ω) ^ 2) P :=
          (h2 (t k)).integrable_sq.mono'
            (((am R k).mono (F.le _)).measurable.pow_const 2).aestronglyMeasurable
            (ae_of_all P fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq R k ω)
        have e := integral_mono ai (h2 (t k)).integrable_sq (sq R k)
        rw [variance_integral hU hQ h0] at e
        change (∫ ω, a R k ω * a R k ω * c ∂P) ≤ c * (v * (t n : ℝ))
        simp_rw [← pow_two, integral_mul_const]
        rw [mul_comm]
        exact
          mul_le_mul_of_nonneg_left
            (e.trans (mul_le_mul_of_nonneg_left (tm (mem_range.mp hk).le) hv)) hc
      _ ≤ _ := by
        rw [← sum_mul, sum_range_sub (fun k => v * (t k : ℝ))]
        nlinarith only [mul_nonneg (mul_nonneg hv (t 0).coe_nonneg)
            (mul_nonneg hv (t n).coe_nonneg)]
  · intro ω
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.mul _ tendsto_const_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ‖U (t k) ω‖)] with
      R hR
    exact (ite_eq_left hR).symm

end C201.Levy
