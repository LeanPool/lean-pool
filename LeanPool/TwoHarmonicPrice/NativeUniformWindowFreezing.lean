/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw

/-! # Local original left-frozen error via the natural uniform stochastic grid
The actual frozen term is the left coefficient times the entire original
driver increment on the same window and sample. -/
@[expose] public section

noncomputable section

open Finset Set Filter MeasureTheory
open scoped Topology ENNReal MeasureTheory InnerProductSpace

namespace C201.AppendixB.Path

/-- Literal original left coefficient times the same whole driver increment. -/
def nativeUniformWindowFrozen {Ω S ι : Type*} [Fintype ι] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (σ : S → ι → ℝ) (W : Icc a b → Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∑ j, σ (X ⟨a, le_rfl, ab⟩ ω) j * (W ⟨b, ab, le_rfl⟩ ω j - W ⟨a, le_rfl, ab⟩ ω j)

private theorem native_window_time_zero {a b : ℝ} (ab : a ≤ b) (n : ℕ) :
    nativeUniformWindowTime ab n 0 = (⟨a, le_rfl, ab⟩ : Icc a b) := by
  simp only [nativeUniformWindowTime, Nat.zero_min, nativeUniformPhysicalDate, Nat.cast_zero,
    mul_zero, zero_div, add_zero]
  exact projIcc_of_mem ab ⟨le_rfl, ab⟩

private theorem native_window_time_last {a b : ℝ} (ab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    nativeUniformWindowTime ab n n = (⟨b, ab, le_rfl⟩ : Icc a b) := by
  apply Subtype.ext
  rw [native_uniform_window_time_val ab hn le_rfl]
  unfold nativeUniformPhysicalDate
  have e : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel_right₀ _ e]
  exact add_sub_cancel a b

private theorem sum_native_increments_telescope (W : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (W (k + 1) - W k)) = W n - W 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Exact natural-grid error of freezing the original coefficient at its
physical left endpoint. This does not need differentiability or a
replacement diffusion. -/
theorem native_uniform_window_left_freezing_energy {Ω S ι : Type*} [M : MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j)) (C : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C) {n : ℕ} (hn : 0 < n) :
    Integrable
        (fun ω =>
          (nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowFrozen ab X σ W ω) ^ 2)
        P ∧
      (∫ ω,
          (nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowFrozen ab X σ W ω) ^
            2 ∂P) =
        ∑ k ∈ range n,
          ((b - a) / (n : ℝ)) *
            ∫ ω,
              ∑ j,
                (σ (X (nativeUniformWindowTime ab n k) ω) j - σ (X ⟨a, le_rfl, ab⟩ ω) j) ^
                  2 ∂P := by
  classical
  let s : Icc a b := ⟨a, le_rfl, ab⟩
  let t := nativeUniformWindowTime ab n
  let dW k j ω := W (t (k + 1)) ω j - W (t k) ω j
  let A k j ω := σ (X (t k) ω) j - σ (X s ω) j
  have st (k : ℕ) : s ≤ t k := (t k).property.1
  have am (k : ℕ) (j : ι) : @Measurable Ω ℝ (F (t k)) _ (A k j) :=
    (Cm (t k) j).sub ((Cm s j).mono (D.pastMono (st k)) le_rfl)
  have cap (k : ℕ) (j : ι) (ω : Ω) : ‖A k j ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (Cb _ _) (Cb _ _))
  have iso := native_uniform_window_isometry P ab hn F W D A (C + C) (add_nonneg Cp Cp) am cap
  have fr (ω : Ω) :
    nativeUniformWindowFrozen ab X σ W ω = ∑ k ∈ range n, ∑ j, σ (X s ω) j * dW k j ω := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    change
      σ (X s ω) j * (W ⟨b, ab, le_rfl⟩ ω j - W s ω j) =
        σ (X s ω) j * ∑ k ∈ range n, (W (t (k + 1)) ω j - W (t k) ω j)
    rw [sum_native_increments_telescope (fun k => W (t k) ω j),
      show t 0 = s from native_window_time_zero ab n,
      show t n = ⟨b, ab, le_rfl⟩ from native_window_time_last ab hn]
  have diff (ω : Ω) :
    nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowFrozen ab X σ W ω =
      nativeAdaptedCurrent A dW n ω := by
    rw [fr]
    simp only [nativeUniformWindowSum, nativeAdaptedCurrent, nativeAdaptedCell, A, dW, t,
      sub_mul, sum_sub_distrib]
  simp_rw [diff]
  exact iso

/-- The local freezing error bound survives passage to the actual natural
L² reading. Bound E is a bound on the original same-path coefficient
difference energy relative to the left date, not on a simulated law. -/
theorem native_uniform_window_L2_left_freezing_bound {Ω S ι : Type*} [M : MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j)) (C E : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C)
    (coefErr :
      ∀ r : Icc a b, (∫ ω, ∑ j, (σ (X r ω) j - σ (X ⟨a, le_rfl, ab⟩ ω) j) ^ 2 ∂P) ≤ E)
    (u : Lp ℝ 2 P)
    (uL2 :
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - u ω) ^ 2 ∂P) atTop
        (𝓝 0)) :
    (∫ ω, (u ω - nativeUniformWindowFrozen ab X σ W ω) ^ 2 ∂P) ≤ (b - a) * E := by
  classical
  let U n := nativeUniformWindowSum ab X σ W (n + 1)
  let Z := nativeUniformWindowFrozen ab X σ W
  let s : Icc a b := ⟨a, le_rfl, ab⟩
  let t : Icc a b := ⟨b, ab, le_rfl⟩
  have st : s ≤ t := ab
  have zm : Measurable Z := by
    unfold Z nativeUniformWindowFrozen
    apply Finset.measurable_fun_sum
    intro j _
    exact
      ((Cm s j).mono (D.pastLe s) le_rfl).mul
        (((D.eval t j).mono (D.pastLe t) le_rfl).sub ((D.eval s j).mono (D.pastLe s) le_rfl))
  have dm (j : ι) : Measurable (fun ω => W t ω j - W s ω j) :=
    ((D.eval t j).mono (D.pastLe t) le_rfl).sub ((D.eval s j).mono (D.pastLe s) le_rfl)
  have zi : Integrable (fun ω => (Z ω) ^ 2) P :=
    (native_adapted_cell_square P (F s) (D.pastLe s) (fun j ω => σ (X s ω) j)
        (fun j ω => W t ω j - W s ω j) C (b - a) Cp (Cm s) (fun j ω => Cb _ j) dm
        (D.fresh s t st) (D.axes s t st) (D.oneInt s t st) (D.mean s t st) (D.twoInt s t st)
        (D.second s t st)).1
  let zp : MemLp Z 2 P := (memLp_two_iff_integrable_sq zm.aestronglyMeasurable).2 zi
  let z := zp.toLp Z
  have Ui (n : ℕ) : Integrable (fun ω => (U n ω) ^ 2) P :=
    (native_uniform_window_isometry P ab (Nat.succ_pos n) F W D
        (fun k j ω => σ (X (nativeUniformWindowTime ab (n + 1) k) ω) j) C Cp
        (fun k j => Cm _ j) (fun _ j ω => Cb _ j)).1
  have Um (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro k _
    apply Finset.measurable_fun_sum
    intro j _
    let r := nativeUniformWindowTime ab (n + 1)
    exact
      ((Cm (r k) j).mono (D.pastLe (r k)) le_rfl).mul
        (((D.eval (r (k + 1)) j).mono (D.pastLe (r (k + 1))) le_rfl).sub
          ((D.eval (r k) j).mono (D.pastLe (r k)) le_rfl))
  let mp (n : ℕ) : MemLp (U n) 2 P := (memLp_two_iff_integrable_sq (Um n)).2 (Ui n)
  let A n := (mp n).toLp (U n)
  have rep (n : ℕ) : A n =ᵐ[P] U n := (mp n).coeFn_toLp
  have zr : z =ᵐ[P] Z := zp.coeFn_toLp
  have sqE (p q : Lp ℝ 2 P) : ‖p - q‖ ^ 2 = ∫ ω, (p ω - q ω) ^ 2 ∂P := by
    have r : ‖p - q‖ ^ 2 = ∫ ω, ((p - q) ω) ^ 2 ∂P := by
      simpa only [L2.inner_def, Real.inner_apply, pow_two] using
        (real_inner_self_eq_norm_sq (p - q)).symm
    exact
      r.trans
        (integral_congr_ae ((Lp.coeFn_sub p q).mono fun ω e => by dsimp only; rw [e]; rfl))
  have eqU (n : ℕ) : ‖A n - u‖ ^ 2 = ∫ ω, (U n ω - u ω) ^ 2 ∂P :=
    (sqE (A n) u).trans (integral_congr_ae ((rep n).mono fun ω e => by dsimp only; rw [e]))
  have hnorm : Tendsto A atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have h := Metric.tendsto_nhds.mp uL2 (ε ^ 2) (sq_pos_of_pos ep)
    filter_upwards [h] with n hn
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) ep.le).mp
    rw [eqU]
    have nn : 0 ≤ ∫ ω, (U n ω - u ω) ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
    change dist (∫ ω, (U n ω - u ω) ^ 2 ∂P) 0 < ε ^ 2 at hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg nn] at hn
  have hnz : Tendsto (fun n => ‖A n - z‖ ^ 2) atTop (𝓝 (‖u - z‖ ^ 2)) :=
    (hnorm.sub tendsto_const_nhds).norm.pow 2
  have bound (n : ℕ) : ‖A n - z‖ ^ 2 ≤ (b - a) * E := by
    have e : ‖A n - z‖ ^ 2 = ∫ ω, (U n ω - Z ω) ^ 2 ∂P := by
      rw [sqE]
      apply integral_congr_ae
      filter_upwards [rep n, zr] with ω a1 a2
      rw [a1, a2]
    rw [e]
    have S :=
      (native_uniform_window_left_freezing_energy P ab F W D X σ Cm C Cp Cb
          (Nat.succ_pos n)).2
    exact
      S.le.trans
        (calc
          _ ≤ ∑ _k ∈ range (n + 1), ((b - a) / ((n + 1 : ℕ) : ℝ)) * E := by
            apply sum_le_sum
            intro k _
            exact
              mul_le_mul_of_nonneg_left (coefErr _)
                (div_nonneg (sub_nonneg.mpr ab) (by positivity))
          _ = _ := by
            simp only [sum_const, card_range, nsmul_eq_mul]
            rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)])
  have r := le_of_tendsto hnz (Eventually.of_forall bound)
  have p : ‖u - z‖ ^ 2 = ∫ ω, (u ω - Z ω) ^ 2 ∂P :=
    (sqE u z).trans (integral_congr_ae (zr.mono fun ω e => by dsimp only; rw [e]))
  exact p ▸ r

end C201.AppendixB.Path
