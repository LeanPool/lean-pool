/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.Denominator
public import LeanPool.KPZDirectedLandscape.Identification.Dau24.Tails.Moments
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Mixture.WallMonotone
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.Tube

/-! # MIX-C36: fourth moment of the avoidance ratio

DAU24-PLAN §2.6 (N5–N6), replacing Dau24 Corollary 3.6 (dau 1092–1145). For the Gibbs window
`[-S, S]` let `X_S(L) = G_L(NI_J) / G_L(NI)` (`avoidRatio`). For each `T > 0` there is
an `S > T` with `E X_S⁴ < ∞` (`avoidRatio_fourth_moment`).

Proof. `bridge_avoid_ratio_bound` with `H = A₂(0) + D + 1`, `D = sup_{[0,T]} |A₂ - A₂(0)|`,
gives `X⁴ ≤ c e^{4κh²} E[e^{4θY} | NI_J]`, `1 ≤ h ≤ 2D + 1`. By the monotone coupling
(DAU-MCJ) `NI_J` may be replaced by `NI`, and the Gibbs property turns the conditional mean into
`e^{4θY}` evaluated at the top line itself. There `Y` is bounded by two top-line increments of
duration `≤ S`, plus `2S²`; for `S` large the coefficients are below the Gaussian rates. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Mixture

open PathLaws PathLaws.DL PathLaws.DL.Draft PathLaws.BrownianBridgeGibbs
  KPZIdentification.Dau24.Interface KPZIdentification.Dau24.Toolkit KPZIdentification.Dau24.Tails

variable {S : ℝ} {T : ℝ≥0}

/-- The avoidance ratio `X = G_L(NI_J) / G_L(NI)` of Dau24 (dau 706–760). -/
@[expose] noncomputable def avoidRatio (hS : -S < S) (T : ℝ) (L : LineEnsemble) : ℝ≥0∞ :=
  (topBridge hS L (topAvoid (-S) S L))⁻¹ * topBridge hS L (jAvoid S T (L 1))

/-- The wall bound `H = g(0) + sup_{[0,T]} |g - g(0)| + 1`. -/
private noncomputable def wallTop (T : ℝ) (g : C(ℝ, ℝ)) : ℝ := g 0 + wallOsc T g + 1

private theorem continuous_liftHeight (T : ℝ) :
    Continuous fun g : C(ℝ, ℝ) => liftHeight T g (wallTop T g) := by
  have h0 := continuous_eval_const (F := C(ℝ, ℝ)) (0 : ℝ)
  have hT := continuous_eval_const (F := C(ℝ, ℝ)) T
  have hH : Continuous (wallTop T) := (h0.add (continuous_wallOsc T)).add continuous_const
  exact (hH.sub h0).max (hH.sub hT)

private theorem liftHeight_bounds {T : ℝ} (hT : 0 ≤ T) (g : C(ℝ, ℝ)) :
    1 ≤ liftHeight T g (wallTop T g) ∧ liftHeight T g (wallTop T g) ≤ 2 * wallOsc T g + 1 := by
  have h0 := wallOsc_nonneg T g
  have h1 := (abs_le.1 (abs_sub_le_wallOsc T g ⟨hT, le_rfl⟩)).1
  unfold liftHeight wallTop
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩

/-- `e^{(u+v+w)/3} ≤ e^u + e^v + e^w`. -/
private theorem exp_third_le (u v w : ℝ) :
    Real.exp ((u + v + w) / 3) ≤ Real.exp u + Real.exp v + Real.exp w := by
  have hu := Real.exp_pos u
  have hv := Real.exp_pos v
  have hw := Real.exp_pos w
  rcases le_total u v with h1 | h1
  · rcases le_total v w with h2 | h2
    · linarith [Real.exp_le_exp.2 (show (u + v + w) / 3 ≤ w by linarith)]
    · linarith [Real.exp_le_exp.2 (show (u + v + w) / 3 ≤ v by linarith)]
  · rcases le_total u w with h2 | h2
    · linarith [Real.exp_le_exp.2 (show (u + v + w) / 3 ≤ w by linarith)]
    · linarith [Real.exp_le_exp.2 (show (u + v + w) / 3 ≤ u by linarith)]

/-- The exponent bookkeeping: for `a = S - T` large, the quadratic form in `(h, Y)` is dominated
by one third of the sum of the admissible Gaussian exponents, plus a constant. -/
private theorem exponent_le {a S γD γI D I J h Y : ℝ} (ha : 0 < a) (haS : a ≤ S)
    (hSa : S ≤ 2 * a) (hD : 0 < γD) (hI : 0 < γI) (ha1 : 96 / γD ≤ a)
    (ha2 : 18 / (γD / 48 * γI) ≤ a) (hD0 : 0 ≤ D) (h1 : 1 ≤ h) (hh : h ≤ 2 * D + 1)
    (hY0 : 0 ≤ Y) (hY : Y ≤ |I| + |J| + 2 * S ^ 2) :
    4 * ((1 / S + 1 / a) / 4) * h ^ 2 + 4 * (h / (2 * a)) * Y ≤
      (γD / 12 + 12 * S ^ 4 / (a ^ 2 * (γD / 48))) +
        (γD * D ^ 2 + γI / S * I ^ 2 + γI / a * J ^ 2) / 3 := by
  set ε := γD / 48
  have hε : 0 < ε := by positivity
  have hS : 0 < S := ha.trans_le haS
  have hinv : 1 / S ≤ 1 / a := one_div_le_one_div_of_le ha haS
  have hinva : 1 / a ≤ ε / 2 := by
    rw [div_le_iff₀ ha]
    have := (div_le_iff₀ hD).1 ha1
    simp only [ε]; linarith
  have hhsq : h ^ 2 ≤ 8 * D ^ 2 + 2 := by nlinarith [sq_nonneg (2 * D - 1)]
  -- First term.
  have e1 : 4 * ((1 / S + 1 / a) / 4) * h ^ 2 ≤ ε * h ^ 2 := by
    have : 4 * ((1 / S + 1 / a) / 4) ≤ ε := by linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  -- Second term: `2 h Y / a ≤ ε h² + Y² / (a² ε)`.
  have e2 : 4 * (h / (2 * a)) * Y ≤ ε * h ^ 2 + Y ^ 2 / (a ^ 2 * ε) := by
    have key : 0 ≤ (ε * h - Y / a) ^ 2 / ε := by positivity
    have : (ε * h - Y / a) ^ 2 / ε =
        ε * h ^ 2 + Y ^ 2 / (a ^ 2 * ε) - 4 * (h / (2 * a)) * Y := by
      field_simp; ring
    linarith
  have hYsq : Y ^ 2 ≤ 3 * (I ^ 2 + J ^ 2) + 12 * S ^ 4 := by
    have h2 := pow_le_pow_left₀ hY0 hY 2
    nlinarith [sq_abs I, sq_abs J, sq_nonneg (|I| - |J|), sq_nonneg (|I| - 2 * S ^ 2),
      sq_nonneg (|J| - 2 * S ^ 2)]
  have hden : 0 < a ^ 2 * ε := by positivity
  have hcoef : 3 / (a ^ 2 * ε) ≤ γI / S / 3 := by
    rw [div_div, div_le_div_iff₀ hden (by positivity)]
    have h3 := (div_le_iff₀ (mul_pos hε hI)).1 ha2
    nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]
  have hcoef' : 3 / (a ^ 2 * ε) ≤ γI / a / 3 :=
    hcoef.trans (by
      have := div_le_div_of_nonneg_left hI.le ha haS
      linarith)
  have e3 : Y ^ 2 / (a ^ 2 * ε) ≤
      γI / S / 3 * I ^ 2 + γI / a / 3 * J ^ 2 + 12 * S ^ 4 / (a ^ 2 * ε) := by
    calc Y ^ 2 / (a ^ 2 * ε) ≤ (3 * (I ^ 2 + J ^ 2) + 12 * S ^ 4) / (a ^ 2 * ε) :=
          div_le_div_of_nonneg_right hYsq hden.le
      _ = 3 / (a ^ 2 * ε) * I ^ 2 + 3 / (a ^ 2 * ε) * J ^ 2 + 12 * S ^ 4 / (a ^ 2 * ε) := by ring
      _ ≤ _ := by
          have i1 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg I)
          have i2 := mul_le_mul_of_nonneg_right hcoef' (sq_nonneg J)
          linarith
  have e4 : 2 * ε * h ^ 2 ≤ γD * D ^ 2 / 3 + γD / 12 := by
    have := mul_le_mul_of_nonneg_left hhsq (show 0 ≤ 2 * ε by positivity)
    simp only [ε] at this ⊢
    linarith
  linarith

/-- The pathwise bound `X⁴ ≤ E[Ψ | NI]` from DAU-L32′ and the monotone coupling. -/
private theorem avoidRatio_pow_le (hS : -S < S) (hS0 : -S < 0)
    (hT : (0 : ℝ) < T) (hTS : (T : ℝ) < S) {p : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hp : ∀ x' y' : ℝ, (brownianBridgeLaw hT x' y' (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Icc 0 (T : ℝ), ℝ)) {Z | ‖Z - brownianBridgePath hT x' y' 0‖ < 1} = p)
    {L : LineEnsemble} (hpos : 0 < topBridge hS L (topAvoid (-S) S L))
    (hl : L 1 (-S) < L 0 (-S)) (hr : L 1 S < L 0 S) :
    avoidRatio hS T L ^ 4 ≤ (topBridge hS L (topAvoid (-S) S L))⁻¹ *
      ∫⁻ X in topAvoid (-S) S L,
        ENNReal.ofReal (32 * Real.exp (4 * ((1 / S + 1 / (S - T)) / 4) *
          liftHeight T (L 1) (wallTop T (L 1)) ^ 2) / p.toReal ^ 4) *
        ENNReal.ofReal (Real.exp (4 * (liftHeight T (L 1) (wallTop T (L 1)) / (2 * (S - T))) *
          outerExcess hS0.le hTS.le (L 0 (-S)) (L 0 S) X)) ∂topBridge hS L := by
  set G := topBridge hS L
  set A := G (topAvoid (-S) S L)
  set B := G (jAvoid S T (L 1))
  set h := liftHeight T (L 1) (wallTop T (L 1))
  set K := ENNReal.ofReal (32 * Real.exp (4 * ((1 / S + 1 / (S - T)) / 4) * h ^ 2) /
    p.toReal ^ 4)
  set φ : C(Icc (-S) S, ℝ) → ℝ≥0∞ := fun X => ENNReal.ofReal (Real.exp
    (4 * (h / (2 * (S - T))) * outerExcess hS0.le hTS.le (L 0 (-S)) (L 0 S) X))
  have hh : 1 ≤ h := (liftHeight_bounds hT.le (L 1)).1
  have hθ : 0 ≤ 4 * (h / (2 * (S - T))) :=
    mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))
  have hφ : Measurable φ := (Real.measurable_exp.comp
    ((measurable_outerExcess hS0.le hTS.le _ _).const_mul _)).ennreal_ofReal
  have hbound : B ^ 5 ≤ K * A ^ 4 * ∫⁻ X in jAvoid S T (L 1), φ X ∂G :=
    bridge_avoid_ratio_bound hS hS0 hT hTS hp0 hp1 hp (L 0 (-S)) (L 0 S) (L 1) (wallTop T (L 1))
      (fun u hu => by
        have := (abs_le.1 (abs_sub_le_wallOsc T (L 1) hu)).2
        unfold wallTop; linarith) hpos
  have hmono := jAvoid_lintegral_le_wallAvoid (T := T) hS (L 0 (-S)) (L 0 S) (L 1) hl hr hφ (fun X
    X' hXX' => by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    refine mul_le_mul_of_nonneg_left ?_ hθ
    exact add_le_add (max_le_max_right _ (sub_le_sub_right (hXX' _) _))
      (max_le_max_right _ (sub_le_sub_right (hXX' _) _)))
  have hA0 : A ≠ 0 := hpos.ne'
  have hAt : A ≠ ∞ := measure_ne_top _ _
  have hAB : A ≤ B := measure_mono fun X hX u _ => hX u
  have hB0 : B ≠ 0 := (hpos.trans_le hAB).ne'
  have hBt : B ≠ ∞ := measure_ne_top _ _
  rw [lintegral_const_mul _ hφ, mul_left_comm]
  calc avoidRatio hS T L ^ 4 = (A⁻¹) ^ 4 * (B ^ 5 * B⁻¹) := by
        change (A⁻¹ * B) ^ 4 = _
        rw [mul_pow, pow_succ B 4, mul_assoc, ENNReal.mul_inv_cancel hB0 hBt, mul_one]
    _ ≤ (A⁻¹) ^ 4 * ((K * A ^ 4 * ∫⁻ X in jAvoid S T (L 1), φ X ∂G) * B⁻¹) :=
        mul_le_mul_right (mul_le_mul_left hbound _) _
    _ = (A⁻¹ * A) ^ 4 * (K * (B⁻¹ * ∫⁻ X in jAvoid S T (L 1), φ X ∂G)) := by ring
    _ = K * (B⁻¹ * ∫⁻ X in jAvoid S T (L 1), φ X ∂G) := by
        rw [ENNReal.inv_mul_cancel hA0 hAt, one_pow, one_mul]
    _ ≤ K * (A⁻¹ * ∫⁻ X in topAvoid (-S) S L, φ X ∂G) := mul_le_mul_right hmono _

/-- **MIX-C36.** For every `T > 0` there is `S > T` with
`E X_S⁴ < ∞`. -/
theorem avoidRatio_fourth_moment
    {P : ProbabilityMeasure LineEnsemble} (hP : IsParabolicAiryLineEnsembleLaw P)
    (hT : (0 : ℝ) < T) :
    ∃ (S : ℝ) (hS : -S < S), -S < 0 ∧ (T : ℝ) < S ∧
      ∫⁻ L, avoidRatio hS T L ^ 4 ∂(P : Measure LineEnsemble) < ∞ := by
  obtain ⟨γD, hγD, hDfin⟩ := ale_wallOsc_sq_moment hP (T : ℝ)
  obtain ⟨γI, hγI, hIfin⟩ := ale_top_increment_sq_moment
  obtain ⟨p, hp0, hp⟩ := dau24_bridge_chord_tube_eq 2 (by norm_num) hT one_pos
  have hp1 : p ≤ 1 := by rw [← hp 0 0]; exact prob_le_one
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
  -- The length of the outer window.
  set a : ℝ := T + 96 / γD + 18 / (γD / 48 * γI)
  have q1 : 0 < 96 / γD := by positivity
  have q2 : 0 < 18 / (γD / 48 * γI) := by positivity
  have ha : 0 < a := by positivity
  set S : ℝ := a + T
  have hST : S - T = a := by simp [S]
  have hTS : (T : ℝ) < S := by simp only [S]; linarith
  have hSpos : 0 < S := by linarith
  have hS : -S < S := by linarith
  have hS0 : -S < 0 := by linarith
  refine ⟨S, hS, hS0, hTS, ?_⟩
  obtain ⟨-, -, -, hstrict, -⟩ := ale_package_hyps hP
  -- The Gibbs test.
  let Ψ : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (32 * Real.exp (4 * ((1 / S + 1 / (S - T)) / 4) *
      liftHeight T q.1.2.2 (wallTop T q.1.2.2) ^ 2) / p.toReal ^ 4) *
    ENNReal.ofReal (Real.exp (4 * (liftHeight T q.1.2.2 (wallTop T q.1.2.2) / (2 * (S - T))) *
      outerExcess hS0.le hTS.le q.1.1 q.1.2.1 q.2))
  have hhm : Measurable fun q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) =>
      liftHeight T q.1.2.2 (wallTop T q.1.2.2) :=
    (continuous_liftHeight T).measurable.comp measurable_fst.snd.snd
  have hYm : Measurable fun q : (ℝ × ℝ × C(ℝ, ℝ)) × C(Icc (-S) S, ℝ) =>
      outerExcess hS0.le hTS.le q.1.1 q.1.2.1 q.2 :=
    ((((ContinuousMap.measurable_eval _).comp measurable_snd).sub measurable_fst.fst).max
      measurable_const).add
      ((((ContinuousMap.measurable_eval _).comp measurable_snd).sub measurable_fst.snd.fst).max
        measurable_const)
  have hΨ : Measurable Ψ :=
    (((Real.measurable_exp.comp ((hhm.pow_const 2).const_mul _)).const_mul _).div_const
      _).ennreal_ofReal.mul
      (Real.measurable_exp.comp (((hhm.div_const _).const_mul _).mul hYm)).ennreal_ofReal
  obtain ⟨hZ, hgibbs⟩ := top_gibbs_lintegral hP hS Ψ hΨ
  have hstep : ∫⁻ L, avoidRatio hS T L ^ 4 ∂(P : Measure LineEnsemble) ≤
      ∫⁻ L, Ψ ((L 0 (-S), L 0 S, L 1), topWindow (-S) S L) ∂(P : Measure LineEnsemble) := by
    rw [hgibbs]
    apply lintegral_mono_ae
    filter_upwards [hZ, hstrict] with L hL hLs
    exact avoidRatio_pow_le hS hS0 hT hTS hp0 hp1 hp hL (hLs (-S) zero_lt_one)
      (hLs S zero_lt_one)
  refine hstep.trans_lt ?_
  -- Pointwise domination by three square-exponentials.
  set K0 := γD / 12 + 12 * S ^ 4 / (a ^ 2 * (γD / 48))
  set c := 32 * Real.exp K0 / p.toReal ^ 4
  have hc : 0 ≤ c := by positivity
  let I : LineEnsemble → ℝ := fun L => (L 0 (-S) + (-S) ^ 2) - (L 0 (-S + S) + (-S + S) ^ 2)
  let J : LineEnsemble → ℝ := fun L => (L 0 T + (T : ℝ) ^ 2) - (L 0 (T + a) + (T + a) ^ 2)
  have hline (t : ℝ) : Measurable fun L : LineEnsemble => L 0 t :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0)
  have mI : Measurable fun L => ENNReal.ofReal (Real.exp (γI / S * I L ^ 2)) :=
    (Real.measurable_exp.comp (((((hline _).add_const _).sub
      ((hline _).add_const _)).pow_const 2).const_mul _)).ennreal_ofReal
  have mD : Measurable fun L : LineEnsemble =>
      ENNReal.ofReal (Real.exp (γD * wallOsc T (L 1) ^ 2)) :=
    (Real.measurable_exp.comp ((((continuous_wallOsc T).measurable.comp
      (measurable_pi_apply 1)).pow_const 2).const_mul _)).ennreal_ofReal
  have hdom : ∀ L : LineEnsemble, Ψ ((L 0 (-S), L 0 S, L 1), topWindow (-S) S L) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (Real.exp (γD * wallOsc T (L 1) ^ 2)) +
        ENNReal.ofReal (Real.exp (γI / S * I L ^ 2)) +
        ENNReal.ofReal (Real.exp (γI / a * J L ^ 2))) := by
    intro L
    obtain ⟨h1, h2⟩ := liftHeight_bounds hT.le (L 1)
    set h := liftHeight T (L 1) (wallTop T (L 1))
    set Y := outerExcess hS0.le hTS.le (L 0 (-S)) (L 0 S) (topWindow (-S) S L)
    have hY : Y ≤ |I L| + |J L| + 2 * S ^ 2 := by
      have i1 : L 0 0 - L 0 (-S) = S ^ 2 - I L := by
        simp only [I, neg_add_cancel]; ring
      have i2 : L 0 T - L 0 S = J L + S ^ 2 - (T : ℝ) ^ 2 := by
        simp only [J, S]; rw [add_comm (T : ℝ) a]; ring
      have j1 : max (L 0 0 - L 0 (-S)) 0 ≤ |I L| + S ^ 2 :=
        max_le (by linarith [neg_abs_le (I L)]) (by positivity)
      have j2 : max (L 0 T - L 0 S) 0 ≤ |J L| + S ^ 2 :=
        max_le (by linarith [le_abs_self (J L), sq_nonneg (T : ℝ)]) (by positivity)
      change max (L 0 0 - L 0 (-S)) 0 + max (L 0 T - L 0 S) 0 ≤ _
      linarith
    have hexp := exponent_le (a := a) (S := S) (I := I L) (J := J L) ha
      (by simp only [S]; linarith [T.coe_nonneg]) (by simp only [S, a]; linarith) hγD hγI
      (by simp only [a]; linarith [T.coe_nonneg]) (by simp only [a]; linarith [T.coe_nonneg])
      (wallOsc_nonneg T (L 1)) h1 h2 (outerExcess_nonneg hS0.le hTS.le _ _ _) hY
    change ENNReal.ofReal (32 * Real.exp (4 * ((1 / S + 1 / (S - T)) / 4) * h ^ 2) /
      p.toReal ^ 4) * ENNReal.ofReal (Real.exp (4 * (h / (2 * (S - T))) * Y)) ≤ _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul hc, hST]
    apply ENNReal.ofReal_le_ofReal
    calc 32 * Real.exp (4 * ((1 / S + 1 / a) / 4) * h ^ 2) / p.toReal ^ 4 *
          Real.exp (4 * (h / (2 * a)) * Y)
        = 32 / p.toReal ^ 4 * Real.exp (4 * ((1 / S + 1 / a) / 4) * h ^ 2 +
            4 * (h / (2 * a)) * Y) := by rw [Real.exp_add]; ring
      _ ≤ 32 / p.toReal ^ 4 * Real.exp (K0 + (γD * wallOsc T (L 1) ^ 2 + γI / S * I L ^ 2 +
            γI / a * J L ^ 2) / 3) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (by positivity)
      _ = c * Real.exp ((γD * wallOsc T (L 1) ^ 2 + γI / S * I L ^ 2 +
            γI / a * J L ^ 2) / 3) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_third_le _ _ _) hc
  refine (lintegral_mono hdom).trans_lt ?_
  have hsum : ∫⁻ L, (ENNReal.ofReal (Real.exp (γD * wallOsc T (L 1) ^ 2)) +
        ENNReal.ofReal (Real.exp (γI / S * I L ^ 2)) +
        ENNReal.ofReal (Real.exp (γI / a * J L ^ 2))) ∂(P : Measure LineEnsemble) =
      ∫⁻ L, ENNReal.ofReal (Real.exp (γD * wallOsc T (L 1) ^ 2)) ∂(P : Measure LineEnsemble) +
        ∫⁻ L, ENNReal.ofReal (Real.exp (γI / S * I L ^ 2)) ∂(P : Measure LineEnsemble) +
        ∫⁻ L, ENNReal.ofReal (Real.exp (γI / a * J L ^ 2)) ∂(P : Measure LineEnsemble) := by
    rw [← lintegral_add_left mD]
    exact lintegral_add_left (mD.add mI) _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨hDfin, hIfin P hP (-S) S hSpos⟩, hIfin P hP T a ha⟩)

end KPZIdentification.Dau24.Mixture

end
