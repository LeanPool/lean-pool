/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellKilledDynkin
public import LeanPool.TwoHarmonicPrice.TwistedCellEnergy

/-! # Finite-horizon and resolvent readbacks of the actual operational cell -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.CellKilling

/-- The one-dimensional killed Dynkin identity. The law in every expectation
is that of the supplied Brownian driver; the right-hand side uses the actual
continuous integral of the killing rate along it. -/
theorem nativeCellKilledFiniteHorizon {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) (Wc : ∀ ω, Continuous (W · ω)) {m b y : ℝ} (hm : 0 ≤ m)
    {q : ℝ → ℝ} (qc : Continuous q) (q0 : ∀ x, 0 ≤ q x) {Q : ℝ} (qb : ∀ x, q x ≤ Q)
    {f f₁ f₂ g : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (f₂c : Continuous f₂) {F C H : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C)
    (f₂b : ∀ x, ‖f₂ x‖ ≤ C) (gc : Continuous g) (H0 : 0 ≤ H) (gb : ∀ x, ‖g x‖ ≤ H)
    (ode : ∀ x, b • f₁ x + m • f₂ x - q x • f x = -g x) {T : ℝ} (T0 : 0 ≤ T) :
    f y =
      observable P (position W m b y) q f T +
        ∫ t in 0..T, observable P (position W m b y) q g t := by
  let Y := position W m b y
  let U := observable P Y q f
  let V := observable P Y q g
  let A (t : ℝ) := V (max 0 t)
  let J (t : ℝ) := f y - ∫ r in 0..t, A r
  have Yc := continuous_position_sample Wc m b y
  have Ym (r : ℝ) : Measurable (Y r) := measurable_const.add (measurable_const.mul (Wm _))
  have Uc :=
    observable_continuousOn P Yc Ym qc q0
      (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt) fb
  have Vc := observable_continuousOn P Yc Ym qc q0 gc gb
  have Ac : Continuous A :=
    Vc.comp_continuous (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  have hJ (t : ℝ) : HasDerivAt J (-A t) t := by
    simpa only [J, zero_sub] using
      (hasDerivAt_const t (f y)).fun_sub
        (intervalIntegral.integral_hasDerivAt_right (Ac.intervalIntegrable 0 t)
          Ac.aestronglyMeasurable.stronglyMeasurableAtFilter Ac.continuousAt)
  have Ud (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt U (-V t) (Ici t) t :=
    nativeCellKilledObservable_hasDerivWithinAt B Wm Wc hm qc q0 qb hf hf₁ f₂c F0 fb C0 f₂b gc
      H0 gb ode ht.1
  have Jd (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt J (-V t) (Ici t) t := by
    simpa only [A, max_eq_right ht.1] using (hJ t).hasDerivWithinAt
  have U0 : U 0 = J 0 := by
    change (∫ ω, survival Y q 0 ω • f (Y 0 ω) ∂P) = f y - ∫ r in 0..(0 : ℝ), A r
    simp only [survival, clock, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      one_smul, sub_zero]
    have hread : (fun ω => f (Y 0 ω)) =ᵐ[P] fun _ => f y := by
      filter_upwards [B.eval_zero_ae_eq_zero] with ω hω
      simp only [Y, position, Real.toNNReal_zero, hω, mul_zero, add_zero]
    rw [integral_congr_ae hread]
    simp
  have hEq :=
    eq_of_has_deriv_right_eq Ud Jd (Uc.mono (fun _ hs => hs.1))
      ((show Continuous J from
          continuous_iff_continuousAt.mpr fun t => (hJ t).continuousAt).continuousOn)
      U0 T ⟨T0, le_rfl⟩
  have read : (∫ t in 0..T, A t) = ∫ t in 0..T, V t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le T0] at ht
    simp only [A, max_eq_right ht.1]
  change U T = f y - ∫ t in 0..T, A t at hEq
  rw [read] at hEq
  exact (eq_sub_iff_add_eq.mp hEq).symm

theorem observable_norm_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : ℝ → Ω → ℝ} {q : ℝ → ℝ} {f : ℝ → ℂ}
    (Yc : ∀ ω, Continuous (Y · ω)) (qc : Continuous q) {c H : ℝ} (qlo : ∀ x, c ≤ q x)
    (fb : ∀ x, ‖f x‖ ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    ‖observable P Y q f t‖ ≤ Real.exp (-(c * t)) * H := by
  refine
    (norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => survival Y q t ω • f (Y t ω))
          (C := Real.exp (-(c * t)) * H) ?_).trans_eq
      (by simp)
  exact
    Eventually.of_forall fun ω => by
      have hnonneg : 0 ≤ survival Y q t ω := (Real.exp_pos _).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact
        mul_le_mul (survival_upper Yc qc qlo ht ω) (fb _) (norm_nonneg _) (Real.exp_pos _).le

/-- The true resolvent value is the original Brownian expectation of the
improper pathwise integral, following Fubini and the exponential tail bound. -/
theorem nativeCellKilledResolvent {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) (Wc : ∀ ω, Continuous (W · ω)) {m b y : ℝ} (hm : 0 ≤ m)
    {q : ℝ → ℝ} (qc : Continuous q) {c Q : ℝ} (c0 : 0 < c) (qlo : ∀ x, c ≤ q x)
    (qb : ∀ x, q x ≤ Q) {f f₁ f₂ g : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (f₂c : Continuous f₂) {F C H : ℝ} (F0 : 0 ≤ F)
    (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C) (f₂b : ∀ x, ‖f₂ x‖ ≤ C) (gc : Continuous g)
    (H0 : 0 ≤ H) (gb : ∀ x, ‖g x‖ ≤ H) (ode : ∀ x, b • f₁ x + m • f₂ x - q x • f x = -g x) :
    f y =
      ∫ ω,
        (∫ t in Ioi (0 : ℝ),
          survival (position W m b y) q t ω • g (position W m b y t ω) ∂volume) ∂P := by
  let Y := position W m b y
  let μ := volume.restrict (Ioi (0 : ℝ))
  let K (p : ℝ × Ω) := survival Y q p.1 p.2 • g (Y p.1 p.2)
  let U := observable P Y q f
  let V := observable P Y q g
  have Yc := continuous_position_sample Wc m b y
  have Ym (r : ℝ) : Measurable (Y r) := measurable_const.add (measurable_const.mul (Wm _))
  have Yj : Measurable (fun p : ℝ × Ω => Y p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable Yc Ym
  have Kj : Measurable K := (measurable_survival_joint Yc Ym qc).smul (gc.measurable.comp Yj)
  have hbound : Integrable (fun t : ℝ => Real.exp (-(c * t)) * H) μ := by
    simpa only [neg_mul] using
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr c0) 0).const_mul H).congr
        (Eventually.of_forall fun x => mul_comm _ _)
  have hp : Integrable K (μ.prod P) := by
    apply
      ((Integrable.comp_fst_iff (μ := μ) (ν := P) (f := fun t => Real.exp (-(c * t)) * H)
                (IsProbabilityMeasure.ne_zero P)).2
            hbound).mono'
        Kj.aestronglyMeasurable
    have hnonneg : ∀ᵐ p ∂μ.prod P, 0 ≤ p.1 := by
      apply
        (Measure.ae_prod_iff_ae_ae
            (measurable_fst (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))))).2
      exact
        (ae_restrict_mem measurableSet_Ioi).mono
          (fun _ hx => Eventually.of_forall fun _ => hx.le)
    filter_upwards [hnonneg] with p hp
    have hs0 : 0 ≤ survival Y q p.1 p.2 := (Real.exp_pos _).le
    change ‖survival Y q p.1 p.2 • g (Y p.1 p.2)‖ ≤ Real.exp (-(c * p.1)) * H
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact
      mul_le_mul (survival_upper Yc qc qlo hp _) (gb _) (norm_nonneg _) (Real.exp_pos _).le
  have iV : Integrable V μ := hp.integral_prod_left
  have U_to_zero : Tendsto U atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have exp0 : Tendsto (fun t : ℝ => Real.exp (-(c * t)) * F) atTop (𝓝 0) := by
      have hn : Tendsto (fun t : ℝ => -(c * t)) atTop atBot := by
        simpa only [id_eq, neg_mul] using
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr c0)
      simpa only [zero_mul, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp hn).mul_const F
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds exp0
        (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht =>
          observable_norm_bound P Yc qc qlo fb ht)
  have sumLim :=
    U_to_zero.add
      (intervalIntegral_tendsto_integral_Ioi (f := V) (μ := volume) 0 iV
        (tendsto_id : Tendsto id atTop atTop))
  have fin (t : ℝ) (ht : 0 ≤ t) : f y = U t + ∫ r in 0..t, V r :=
    nativeCellKilledFiniteHorizon B Wm Wc hm qc (fun x => c0.le.trans (qlo x)) qb hf hf₁ f₂c
      F0 fb C0 f₂b gc H0 gb ode ht
  have constLim : Tendsto (fun t : ℝ => U t + ∫ r in 0..t, V r) atTop (𝓝 (f y)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fin)
  have he : f y = ∫ t, V t ∂μ := by
    simpa only [zero_add, id_eq] using tendsto_nhds_unique constLim sumLim
  rw [he]
  change (∫ t, ∫ ω, K (t, ω) ∂P ∂μ) = ∫ ω, ∫ t, K (t, ω) ∂μ ∂P
  rw [← integral_prod K hp, integral_prod_symm K hp]

/-- Momentum-system bound to the actual Fourier mode of the operational
resolvent, including a constant nonnegative killing rate from relative noise.
The global derivatives and their boundedness concern the real lifted solution. -/
theorem nativeCellFourierResolvent {Ω : Type*} [M : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P)
    (Wm : ∀ r, Measurable (W r)) (Wc : ∀ ω, Continuous (W · ω)) {m b y eps : ℝ} (hm : 0 < m)
    (heps : 0 ≤ eps) (n : ℤ) (rho : ℝ → ℝ) (ρc : Continuous rho) {c Q : ℝ} (c0 : 0 < c)
    (ρlo : ∀ x, c ≤ rho x) (ρhi : ∀ x, rho x ≤ Q) {f p : ℝ → ℂ}
    (hf : ∀ x, HasDerivAt f ((1 / m : ℝ) • p x) x)
    (hp :
      ∀ x,
        HasDerivAt p
          ((-b / m : ℝ) • p x + (rho x + eps * (n : ℝ) ^ 2) • f x -
            rho x • CellEnergy.phase n x)
          x)
    {F C : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C)
    (f₂b :
      ∀ x,
        ‖(1 / m : ℝ) •
              ((-b / m : ℝ) • p x + (rho x + eps * (n : ℝ) ^ 2) • f x -
                rho x • CellEnergy.phase n x)‖ ≤
          C) :
    f y =
      ∫ ω,
        (∫ t in Ioi (0 : ℝ),
          survival (position W m b y) (fun x => rho x + eps * (n : ℝ) ^ 2) t ω •
            (rho (position W m b y t ω) •
              CellEnergy.phase n (position W m b y t ω)) ∂volume) ∂P := by
  let q (x : ℝ) := rho x + eps * (n : ℝ) ^ 2
  let g (x : ℝ) := rho x • CellEnergy.phase n x
  let f₁ (x : ℝ) := (1 / m : ℝ) • p x
  let f₂ (x : ℝ) := (1 / m : ℝ) • ((-b / m : ℝ) • p x + q x • f x - g x)
  have qc : Continuous q := ρc.add continuous_const
  have pc : Continuous p := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have phasec : Continuous (CellEnergy.phase n) := by unfold CellEnergy.phase; fun_prop
  have gc : Continuous g := ρc.smul phasec
  have pscale : Continuous (fun x => (-b / m : ℝ) • p x) :=
    (continuous_const : Continuous (fun _ : ℝ => -b / m)).smul pc
  have f₂c : Continuous f₂ :=
    (continuous_const : Continuous (fun _ : ℝ => 1 / m)).smul
      ((pscale.add (qc.smul fc)).sub gc)
  have ode (x : ℝ) : b • f₁ x + m • f₂ x - q x • f x = -g x := by
    have hcancel : m * (1 / m : ℝ) = 1 := by field_simp
    dsimp only [f₁, f₂]
    simp only [smul_smul, hcancel, one_smul]
    have hb : b * (1 / m : ℝ) = -(-b / m) := by ring
    rw [hb, neg_smul]
    abel
  exact
    nativeCellKilledResolvent B Wm Wc hm.le qc (Q := Q + eps * (n : ℝ) ^ 2) c0
      (fun x => (ρlo x).trans (le_add_of_nonneg_right (mul_nonneg heps (sq_nonneg _))))
      (fun x => add_le_add (ρhi x) le_rfl) hf (fun x => (hp x).const_smul (1 / m : ℝ)) f₂c F0
      fb C0 f₂b gc (c0.le.trans (ρlo y) |>.trans (ρhi y))
      (fun x => by
        simpa only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (c0.le.trans (ρlo x)),
          CellEnergy.phase, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero, mul_one] using
          ρhi x)
      ode

end C201.AppendixB.CellKilling
