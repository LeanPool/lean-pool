/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWeakWindowMomentComparison
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Same-driver uniqueness on the actual weak-solution filtration -/
@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

private theorem exponential_window_integral (a b rate : ℝ) (hrate : rate ≠ 0) :
    (∫ s in a..b, Real.exp (rate * (s - a))) = (Real.exp (rate * (b - a)) - 1) / rate := by
  let F (s : ℝ) := Real.exp (rate * (s - a)) / rate
  have hd (s : ℝ) : HasDerivAt F (Real.exp (rate * (s - a))) s := by
    have lin : HasDerivAt (fun t => rate * (t - a)) rate s := by
      simpa only [mul_one, id_eq] using! ((hasDerivAt_id s).sub_const a).const_mul rate
    convert lin.exp.div_const rate using 1
    exact (mul_div_cancel_right₀ _ hrate).symm
  have hc : Continuous (fun s => Real.exp (rate * (s - a))) :=
    continuous_const.mul (continuous_id.sub continuous_const) |>.rexp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable a b)]
  simp only [F, sub_self, mul_zero, Real.exp_zero, sub_div]

/-- A bounded nonnegative error vanishes if it lies below the physical
integral of every continuous deterministic envelope of itself. The
exponential envelope avoids a separate joint measurability assumption
for the expected error as a function of time. -/
theorem nativeWeakWindow_error_eq_zero_of_envelopes {a b : ℝ} (ab : a ≤ b) (f : Icc a b → ℝ)
    (f0 : ∀ t, 0 ≤ f t) (B : ℝ) (fB : ∀ t, f t ≤ B) {K : ℝ} (K0 : 0 ≤ K)
    (est :
      ∀ E : ℝ → ℝ,
        Continuous E →
          (∀ t : Icc a b, 0 ≤ E t) →
            (∀ t : Icc a b, f t ≤ E t) → ∀ t : Icc a b, f t ≤ K * (∫ s in a..(t : ℝ), E s)) :
    ∀ t, f t = 0 := by
  let left : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let rate := K + 1
  have lp : 0 < rate := by dsimp [rate]; linarith
  let q (t : Icc a b) := Real.exp (-(rate * ((t : ℝ) - a))) * f t
  have q0 (t : Icc a b) : 0 ≤ q t := mul_nonneg (Real.exp_nonneg _) (f0 t)
  have qb (t : Icc a b) : q t ≤ B := by
    calc
      _ ≤ 1 * f t := by
        apply mul_le_mul_of_nonneg_right _ (f0 t)
        exact
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg lp.le (sub_nonneg.mpr t.2.1)))
      _ ≤ _ := by simpa only [one_mul] using fB t
  let M := sSup (Set.range q)
  have up : BddAbove (Set.range q) := by
    refine ⟨B, ?_⟩
    intro z hz
    obtain ⟨t, ht⟩ := hz
    rw [← ht]
    exact qb t
  have norm_le (t : Icc a b) : q t ≤ M := le_csSup up (Set.mem_range_self t)
  have M0 : 0 ≤ M := (q0 left).trans (norm_le left)
  let E (s : ℝ) := M * Real.exp (rate * (s - a))
  have Ec : Continuous E :=
    continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const)).rexp
  have E0 (t : Icc a b) : 0 ≤ E t := mul_nonneg M0 (Real.exp_nonneg _)
  have inverse (t : Icc a b) :
    Real.exp (-(rate * ((t : ℝ) - a))) * Real.exp (rate * ((t : ℝ) - a)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have f_eq (t : Icc a b) : f t = Real.exp (rate * ((t : ℝ) - a)) * q t := by
    change f t = Real.exp (rate * ((t : ℝ) - a)) * (Real.exp (-(rate * ((t : ℝ) - a))) * f t)
    rw [← mul_assoc, mul_comm (Real.exp (rate * ((t : ℝ) - a))) _, inverse, one_mul]
  have env (t : Icc a b) : f t ≤ E t := by
    rw [f_eq t, show E t = Real.exp (rate * ((t : ℝ) - a)) * M from mul_comm _ _]
    exact mul_le_mul_of_nonneg_left (norm_le t) (Real.exp_nonneg _)
  have Eint (t : Icc a b) :
    (∫ s in a..(t : ℝ), E s) = M * ((Real.exp (rate * ((t : ℝ) - a)) - 1) / rate) := by
    unfold E
    rw [intervalIntegral.integral_const_mul, exponential_window_integral _ _ _ lp.ne']
  have close (t : Icc a b) : q t ≤ (K / rate) * M := by
    calc
      _ ≤ Real.exp (-(rate * ((t : ℝ) - a))) * (K * (∫ s in a..(t : ℝ), E s)) :=
        mul_le_mul_of_nonneg_left (est E Ec E0 env t) (Real.exp_nonneg _)
      _ ≤
          Real.exp (-(rate * ((t : ℝ) - a))) *
            (K * (M * (Real.exp (rate * ((t : ℝ) - a)) / rate))) := by
        rw [Eint]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        apply mul_le_mul_of_nonneg_left _ K0
        apply mul_le_mul_of_nonneg_left _ M0
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) lp.le
      _ = (K / rate) * M := by
        calc
          _ =
              (Real.exp (-(rate * ((t : ℝ) - a))) * Real.exp (rate * ((t : ℝ) - a))) *
                  (K / rate) *
                M :=
            by ring
          _ = _ := by rw [inverse, one_mul]
  have Mclose : M ≤ (K / rate) * M := by
    apply csSup_le ⟨q left, Set.mem_range_self left⟩
    intro z hz
    obtain ⟨t, ht⟩ := hz
    rw [← ht]
    exact close t
  have coeff : K / rate < 1 := (div_lt_one lp).2 (by dsimp only [rate]; linarith)
  have Mzero : M = 0 := by
    by_contra e
    have mp : 0 < M := lt_of_le_of_ne M0 (Ne.symm e)
    exact not_lt_of_ge Mclose (by simpa only [one_mul] using mul_lt_mul_of_pos_right coeff mp)
  intro t
  apply le_antisymm _ (f0 t)
  have qt : q t ≤ 0 := by simpa only [Mzero] using norm_le t
  rw [f_eq t]
  simpa only [mul_zero] using
    mul_le_mul_of_nonneg_left qt (Real.exp_nonneg (rate * ((t : ℝ) - a)))

private theorem sq_integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (fm : Measurable f) {B : ℝ} (B0 : 0 ≤ B)
    (fb : ∀ ω, ‖f ω‖ ≤ B) : Integrable (fun ω => (f ω) ^ 2) P := by
  apply (integrable_const (B ^ 2)).mono' (fm.pow_const 2).aestronglyMeasurable
  exact
    Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (norm_nonneg (f ω)) B0).2 (fb ω)

/-- Same-driver pathwise uniqueness for two supplied source weak solutions.
Initial states cancel before any expected-square bound. -/
theorem nativeWeakWindow_indistinguishable {Ω d m : Type*} [M : MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) [IsProbabilityMeasure P] {a b : ℝ}
    (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness P F W) (β : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (X Z : Icc a b → Ω → d → ℝ)
    (hX : NativeWindowWeakSolution P ab F W β σ Y X)
    (hZ : NativeWindowWeakSolution P ab F W β σ Y Z) (C Lb Ls : ℝ) (C0 : 0 ≤ C)
    (βc : ∀ i, Continuous fun x => β x i) (βb : ∀ x i, ‖β x i‖ ≤ C)
    (σm : ∀ i j, Measurable fun x => σ x i j) (σb : ∀ x i j, ‖σ x i j‖ ≤ C)
    (βL : ∀ x y, (∑ i, (β x i - β y i) ^ 2) ≤ Lb ^ 2 * ∑ i, (x i - y i) ^ 2)
    (σL : ∀ x y, (∑ i, ∑ j, (σ x i j - σ y i j) ^ 2) ≤ Ls ^ 2 * ∑ i, (x i - y i) ^ 2) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  classical
  let H := b - a
  let E (t : Icc a b) (i : d) := ∫ ω, (X t ω i - Z t ω i) ^ 2 ∂P
  let f (t : Icc a b) := ∑ i, E t i
  have H0 : 0 ≤ H := sub_nonneg.mpr ab
  have E0 (t : Icc a b) (i : d) : 0 ≤ E t i := integral_nonneg fun _ => sq_nonneg _
  have f0 (t : Icc a b) : 0 ≤ f t := sum_nonneg fun i _ => E0 t i
  have xm (t : Icc a b) : Measurable (X t) := (hX.adapted t).mono (wd.pastLe t) le_rfl
  have zm (t : Icc a b) : Measurable (Z t) := (hZ.adapted t).mono (wd.pastLe t) le_rfl
  let db (t : Icc a b) (i : d) (ω : Ω) := β (X t ω) i - β (Z t ω) i
  let ds (t : Icc a b) (i : d) (j : m) (ω : Ω) := σ (X t ω) i j - σ (Z t ω) i j
  have db_norm (t : Icc a b) (i : d) (ω : Ω) : ‖db t i ω‖ ≤ 2 * C := by
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (βb _ i) (βb _ i))
  have ds_norm (t : Icc a b) (i : d) (j : m) (ω : Ω) : ‖ds t i j ω‖ ≤ 2 * C := by
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (σb _ i j) (σb _ i j))
  have db_i (t : Icc a b) (i : d) : Integrable (fun ω => (db t i ω) ^ 2) P :=
    sq_integrable_of_bounded
      (((βc i).measurable.comp (xm t)).sub ((βc i).measurable.comp (zm t))) (by positivity)
      (db_norm t i)
  have ds_i (t : Icc a b) (i : d) (j : m) : Integrable (fun ω => (ds t i j ω) ^ 2) P :=
    sq_integrable_of_bounded (((σm i j).comp (xm t)).sub ((σm i j).comp (zm t)))
      (by positivity) (ds_norm t i j)
  have dsum_i (t : Icc a b) (i : d) : Integrable (fun ω => ∑ j, (ds t i j ω) ^ 2) P :=
    integrable_finsetSum _ fun j _ => ds_i t i j
  have betaRow (i : d) (x y : d → ℝ) : (β x i - β y i) ^ 2 ≤ Lb ^ 2 * ∑ j, (x j - y j) ^ 2 :=
    (single_le_sum (fun j _ => sq_nonneg (β x j - β y j)) (mem_univ i)).trans (βL x y)
  have noiseRow (i : d) (x y : d → ℝ) :
    (∑ j, (σ x i j - σ y i j) ^ 2) ≤ Ls ^ 2 * ∑ j, (x j - y j) ^ 2 :=
    (single_le_sum (fun k _ => sum_nonneg fun j _ => sq_nonneg (σ x k j - σ y k j))
          (mem_univ i)).trans
      (σL x y)
  let B0 : ℝ := (2 * C) ^ 2
  let S0 : ℝ := (Fintype.card m : ℝ) * B0
  have b0 : 0 ≤ B0 := sq_nonneg _
  have s0 : 0 ≤ S0 := by dsimp only [S0]; positivity
  have baseB (t : Icc a b) (i : d) : (∫ ω, (db t i ω) ^ 2 ∂P) ≤ B0 := by
    have h : ∀ ω, (db t i ω) ^ 2 ≤ B0 := fun ω => by
      simpa only [Real.norm_eq_abs, sq_abs, B0] using
        (sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * C)).2 (db_norm t i ω)
    exact (integral_mono (db_i t i) (integrable_const B0) h).trans_eq (by simp)
  have baseS (t : Icc a b) (i : d) : (∫ ω, ∑ j, (ds t i j ω) ^ 2 ∂P) ≤ S0 := by
    have h (ω : Ω) : (∑ j, (ds t i j ω) ^ 2) ≤ S0 := by
      calc
        _ ≤ ∑ _j : m, B0 := by
          apply sum_le_sum
          intro j _
          simpa only [Real.norm_eq_abs, sq_abs, B0] using
            (sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * C)).2 (ds_norm t i j ω)
        _ = _ := by simp [S0]
    exact (integral_mono (dsum_i t i) (integrable_const S0) h).trans_eq (by simp)
  have base (t : Icc a b) (i : d) :=
    nativeWeakWindow_row_envelope P ab F W wd β σ Y X Z hX hZ t i C Lb C0 (βc i)
      (fun x => βb x i) (betaRow i) (σm i) (fun x j => σb x i j) (fun _ => B0) (fun _ => S0)
      continuous_const continuous_const (fun s => baseB s i) (fun s => baseS s i)
  have Eint (t : Icc a b) (i : d) : Integrable (fun ω => (X t ω i - Z t ω i) ^ 2) P :=
    (base t i).1
  have fB (t : Icc a b) : f t ≤ (Fintype.card d : ℝ) * (4 * H * (H * B0) + 8 * (H * S0)) := by
    have h0 : 0 ≤ (t : ℝ) - a := sub_nonneg.mpr t.2.1
    have hh : (t : ℝ) - a ≤ H := sub_le_sub_right t.2.2 _
    calc
      _ ≤ ∑ _i : d, (4 * H * (H * B0) + 8 * (H * S0)) := by
        apply sum_le_sum
        intro i _
        apply (base t i).2.trans
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        gcongr
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]
  have ener (t : Icc a b) (i : d) : (∫ ω, (db t i ω) ^ 2 ∂P) ≤ Lb ^ 2 * f t := by
    have D : Integrable (fun ω => Lb ^ 2 * ∑ j, (X t ω j - Z t ω j) ^ 2) P :=
      (integrable_finsetSum _ (fun j _ => Eint t j)).const_mul _
    calc
      _ ≤ ∫ ω, Lb ^ 2 * ∑ j, (X t ω j - Z t ω j) ^ 2 ∂P :=
        integral_mono (db_i t i) D (fun ω => betaRow i (X t ω) (Z t ω))
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ => Eint t j)]
  have enerS (t : Icc a b) (i : d) : (∫ ω, ∑ j, (ds t i j ω) ^ 2 ∂P) ≤ Ls ^ 2 * f t := by
    have D : Integrable (fun ω => Ls ^ 2 * ∑ j, (X t ω j - Z t ω j) ^ 2) P :=
      (integrable_finsetSum _ (fun j _ => Eint t j)).const_mul _
    calc
      _ ≤ ∫ ω, Ls ^ 2 * ∑ j, (X t ω j - Z t ω j) ^ 2 ∂P :=
        integral_mono (dsum_i t i) D (fun ω => noiseRow i (X t ω) (Z t ω))
      _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ => Eint t j)]
  let K := (Fintype.card d : ℝ) * (4 * H * Lb ^ 2 + 8 * Ls ^ 2)
  have K0 : 0 ≤ K := by dsimp only [K]; positivity
  have finish : ∀ t, f t = 0 := by
    apply nativeWeakWindow_error_eq_zero_of_envelopes ab f f0 _ fB K0
    intro g gc gp gd t
    have g0 : 0 ≤ ∫ s in a..(t : ℝ), g s := by
      apply intervalIntegral.integral_nonneg t.2.1
      intro s hs
      exact gp ⟨s, hs.1, hs.2.trans t.2.2⟩
    have u (i : d) : E t i ≤ (4 * H * Lb ^ 2 + 8 * Ls ^ 2) * (∫ s in a..(t : ℝ), g s) := by
      have h :=
        (nativeWeakWindow_row_envelope P ab F W wd β σ Y X Z hX hZ t i C Lb C0 (βc i)
            (fun x => βb x i) (betaRow i) (σm i) (fun x j => σb x i j) (fun s => Lb ^ 2 * g s)
            (fun s => Ls ^ 2 * g s) (continuous_const.mul gc) (continuous_const.mul gc)
            (fun s => (ener s i).trans (mul_le_mul_of_nonneg_left (gd s) (sq_nonneg Lb)))
            (fun s => (enerS s i).trans (mul_le_mul_of_nonneg_left (gd s) (sq_nonneg Ls)))).2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
      apply h.trans
      have hh : (t : ℝ) - a ≤ H := sub_le_sub_right t.2.2 _
      have mulh : 4 * ((t : ℝ) - a) * Lb ^ 2 ≤ 4 * H * Lb ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (sq_nonneg Lb)
      calc
        _ = (4 * ((t : ℝ) - a) * Lb ^ 2 + 8 * Ls ^ 2) * (∫ s in a..(t : ℝ), g s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add mulh le_rfl) g0
    calc
      _ ≤ ∑ _i : d, (4 * H * Lb ^ 2 + 8 * Ls ^ 2) * (∫ s in a..(t : ℝ), g s) :=
        sum_le_sum fun i _ => u i
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, K, mul_assoc]
  have at_time (t : Icc a b) : X t =ᵐ[P] Z t := by
    have row (i : d) : E t i = 0 := by
      apply le_antisymm _ (E0 t i)
      exact (single_le_sum (fun j _ => E0 t j) (mem_univ i)).trans_eq (finish t)
    have zr (i : d) : ∀ᵐ ω ∂P, (X t ω i - Z t ω i) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X t ω i - Z t ω i)) (Eint t i)).1
        (row i)
    filter_upwards [ae_all_iff.2 zr] with ω hw
    funext i
    nlinarith only [hw i]
  let N (j : ℕ) := 1 * 2 ^ j
  let date (p : (j : ℕ) × Fin (N j + 1)) := nativeUniformWindowTime ab (N p.1) p.2
  have dense : DenseRange date := (native_signed_physical_dyadic_clocks ab Nat.one_pos).2
  have eqs : ∀ᵐ ω ∂P, ∀ p, X (date p) ω = Z (date p) ω :=
    ae_all_iff.2 fun p => at_time (date p)
  filter_upwards [hX.continuous, hZ.continuous, eqs] with ω cx cz he t
  have ee : closure (Set.range date) ⊆ {t : Icc a b | X t ω = Z t ω} :=
    closure_minimal
      (by
        intro s hs
        obtain ⟨p, hp⟩ := hs
        rw [← hp]
        exact he p)
      (isClosed_eq cx cz)
  exact ee (dense t)

end C201.AppendixB.Path
