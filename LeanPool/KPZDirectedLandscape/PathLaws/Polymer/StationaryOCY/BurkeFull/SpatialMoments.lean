/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffMoments

/-! # Spatial moments -/

@[expose] public section

/-!
# A common moment majorant for localized spatial insertions

R, `LP_logZRL`, `expec_Q`, `pf_uxeps1`, and `moll_Dmom`, as used in
Z, `lem:mollified-ibp`. A polynomial of the common Brownian envelope
controls every cutoff, starting point in the window, and level.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Moments

/-- Averaging the polynomial insertion bound only requires the first
endpoint moment; R, `moll_Dmom`. -/
theorem velocity_integral_bound {n : ℕ} (φ : RealMollifier) (ε : Scale)
    (A : ℝ≥0) (k : Fin (n + 1)) :
    ∃ V : ℝ, 0 < V ∧ ∀ {β : PositiveReal} (M : PolyModel β n)
      (u : Icc (-(A : ℝ)) A) (μ : Measure (JumpTimes (n - k.val)))
      [IsProbabilityMeasure μ],
      (∀ᵐ γ ∂μ, γ ∈ closedSimplex (n - k.val)) →
      Integrable (fun γ => jump γ (Fin.last (n - k.val))) μ →
      Integrable (velocityε M φ ε u.val k) μ ∧
      (∫ γ, |velocityε M φ ε u.val k γ| ∂μ) ≤
        V * (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal *
          (1 + ∫ γ, jump γ (Fin.last (n - k.val)) ∂μ) := by
  obtain ⟨C, hC, hn⟩ := noise_polynomial_bound (n := n) φ ε
  obtain ⟨D, hD, hH⟩ := H_polynomial_bound k A A.coe_nonneg
  refine ⟨2 * D * C, by positivity, ?_⟩
  intro β M u μ hμ hs hi
  let E := (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  -- The Hamiltonian formula applied to the noise gives endpoint growth.
  have hv : ∀ᵐ γ ∂μ, |velocityε M φ ε u.val k γ| ≤
      (2 * D * C) * E * (1 + jump γ (Fin.last (n - k.val))) := by
    filter_upwards [hs] with γ hγ
    let T := jump γ (Fin.last (n - k.val))
    have hT : 0 ≤ T := (jump_bounds hγ _).1
    have hp : T ^ (3 / 4 : ℝ) ≤ 1 + T := by
      by_cases ht : T ≤ 1
      · exact (Real.rpow_le_one hT ht (by norm_num)).trans (le_add_of_nonneg_right hT)
      · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht)
          (by norm_num : (3 / 4 : ℝ) ≤ 1)
        rw [Real.rpow_one] at h
        exact h.trans (le_add_of_nonneg_left zero_le_one)
    have hh := hH (noiseEnvironment M φ ε) (C * E) (by positivity)
      (hn M) u.val (abs_le.mpr u.property) γ hγ
    rw [velocity_eq]
    apply hh.trans
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ D * (C * E) by positivity)
    have hn' := mul_nonneg (show 0 ≤ D * C * E by positivity) hT
    dsimp only [T] at *
    nlinarith only [hm, hn']
  -- The first endpoint moment proves integrability before averaging.
  have hg : Integrable (fun γ => (2 * D * C) * E *
      (1 + jump γ (Fin.last (n - k.val)))) μ :=
    ((integrable_const 1).add hi).const_mul _
  have hiv := hg.mono' (continuous_velocity M φ ε u.val k).aestronglyMeasurable
    (hv.mono fun γ hγ => (show ‖velocityε M φ ε u.val k γ‖ ≤ _ from hγ))
  refine ⟨hiv, ?_⟩
  have hh := integral_mono_ae hiv.abs hg hv
  simpa only [integral_const_mul, integral_add (integrable_const 1) hi,
    integral_const, probReal_univ, smul_eq_mul, one_mul] using hh

private theorem polynomial_assembly (E s p q r : ℝ) (hE : 1 ≤ E)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    p * (1 + (s * E) ^ 4) + q * E * (1 + r * (1 + (s * E) ^ 4)) ≤
      (p * (1 + s ^ 4) + q * (1 + r * (1 + s ^ 4))) * E ^ 8 := by
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hE4 : 1 ≤ E ^ 4 := one_le_pow₀ hE
  have hH : 1 + (s * E) ^ 4 ≤ (1 + s ^ 4) * E ^ 4 := by
    rw [mul_pow]
    nlinarith only [hE4]
  have h48 : E ^ 4 ≤ E ^ 8 := pow_le_pow_right₀ hE (by norm_num)
  have h58 : E ^ 5 ≤ E ^ 8 := pow_le_pow_right₀ hE (by norm_num)
  have hlog : p * (1 + (s * E) ^ 4) ≤ p * (1 + s ^ 4) * E ^ 8 := by
    calc
      _ ≤ p * ((1 + s ^ 4) * E ^ 4) := mul_le_mul_of_nonneg_left hH hp
      _ ≤ p * ((1 + s ^ 4) * E ^ 8) := by gcongr
      _ = _ := by ring
  have hmean : 1 + r * (1 + (s * E) ^ 4) ≤ (1 + r * (1 + s ^ 4)) * E ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hH hr
    nlinarith only [h, hE4]
  have hvel : q * E * (1 + r * (1 + (s * E) ^ 4)) ≤
      q * (1 + r * (1 + s ^ 4)) * E ^ 8 := by
    calc
      _ ≤ q * E * ((1 + r * (1 + s ^ 4)) * E ^ 4) :=
        mul_le_mul_of_nonneg_left hmean (mul_nonneg hq hE0)
      _ = q * (1 + r * (1 + s ^ 4)) * E ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h58 (by positivity)
  nlinarith only [hlog, hvel]

/-- At one level both cutoff and uncut free energies and spatial
insertions have one polynomial envelope bound; R, `moll_Dmom`. -/
theorem uniform_level_bound (β : PositiveReal) {n : ℕ}
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0) (k : Fin (n + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : PolyModel β n),
      let E := (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
      (∀ (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
        (L : StationaryOneLevel.CutoffScale A) (u : Icc (-(A : ℝ)) A),
        Integrable (velocityε M φ ε u.val k) (Q_L M φ ε A χ hχ L u k) ∧
        |F_L M φ ε A χ hχ L u k| +
          (∫ γ, |velocityε M φ ε u.val k γ| ∂Q_L M φ ε A χ hχ L u k) ≤ C * E ^ 8) ∧
      (∀ (u : Icc (-(A : ℝ)) A),
        Integrable (velocityε M φ ε u.val k) (Qε M φ ε u.val k) ∧
        |Fε M φ ε u.val k| +
          (∫ γ, |velocityε M φ ε u.val k γ| ∂Qε M φ ε u.val k) ≤ C * E ^ 8) := by
  obtain ⟨c, hc, hsm⟩ := mollification_polynomial_bound (n := n)
    φ.toFun (mollifier_domain φ)
  obtain ⟨B, hB, hcutlog⟩ := uniform_cutoff_log_bound β k A
  obtain ⟨D, hD, hlog⟩ := uniform_log_Z_bound β k A A.coe_nonneg
  obtain ⟨U, hU, hcutT⟩ := uniform_cutoff_endpoint_bound β k A
  obtain ⟨T, hT, hfullT⟩ := Q_terminal_moment_bound β k A A.coe_nonneg 1
  obtain ⟨V, hV, hv⟩ := velocity_integral_bound φ ε A k
  let s := 1 + c
  let p := β.val⁻¹ * (B + D)
  let r := U + T
  let C := p * (1 + s ^ 4) + V * (1 + r * (1 + s ^ 4))
  have hp : 0 < p := mul_pos (inv_pos.mpr β.property) (add_pos hB hD)
  have hr : 0 < r := add_pos hU hT
  refine ⟨C, by dsimp only [C]; positivity, fun M => ?_⟩
  let E := (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  have hE : 1 ≤ E :=
    (polynomialBrownianEnvelope_bound_provider _ M.val.val M.property.2.ne).1
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hs : 1 ≤ s := by dsimp only [s]; linarith only [hc]
  have hsE : 1 ≤ s * E := hE.trans (le_mul_of_one_le_left hE0 hs)
  -- One multiple of the original envelope controls the smoothed environment.
  have henv (i : Fin (n + 1)) (t : ℝ) :
      |(smoothedModel M φ ε).val i t| ≤ s * E * (1 + |t| ^ (3 / 4 : ℝ)) := by
    have h := (hsm M.val.val E hE0 (polynomial_bound M)
      ⟨ε.val, ε.property.1.le⟩ ε.property.2 i t).2
    apply h.trans
    dsimp only [s]
    nlinarith only [show 0 ≤ E * (1 + |t| ^ (3 / 4 : ℝ)) by positivity]
  -- Combine free-energy and endpoint bounds into a fixed polynomial.
  have hpoly := polynomial_assembly E s p V r hE hp.le hV.le hr.le
  have hFbound (f : ℝ) (hl : |f| ≤ (B + D) * (1 + (s * E) ^ 4)) :
      |β.val⁻¹ * f| ≤ p * (1 + (s * E) ^ 4) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr β.property)]
    refine (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr β.property.le)).trans_eq ?_
    dsimp only [p]
    ring
  have hcombine (f v z : ℝ) (hf : |f| ≤ p * (1 + (s * E) ^ 4))
      (hz : z ≤ r * (1 + (s * E) ^ 4)) (hvel : v ≤ V * E * (1 + z)) :
      |f| + v ≤ C * E ^ 8 := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hz 1)
      (mul_nonneg hV.le hE0)
    exact (add_le_add hf (hvel.trans hh)).trans hpoly
  constructor
  · intro χ hχ L u
    have ht := hcutT (smoothedModel M φ ε) (s * E) hsE henv χ hχ L u
    have : IsProbabilityMeasure (Q_L M φ ε A χ hχ L u k) := Q_L_probability M φ ε A χ hχ L u k
    have hsupp : ∀ᵐ γ ∂Q_L M φ ε A χ hχ L u k, γ ∈ closedSimplex (n - k.val) :=
      (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β (n - k.val))
    have hvel := hv M u (Q_L M φ ε A χ hχ L u k) hsupp ht.1
    refine ⟨hvel.1, hcombine _ _ _ ?_ ?_ hvel.2⟩
    · apply hFbound
      have h := hcutlog (smoothedModel M φ ε) (s * E) hsE henv χ hχ L u
      have hn : 0 ≤ D * (1 + (s * E) ^ 4) := by positivity
      dsimp only [F_L, Z_L]
      exact h.trans (by nlinarith only [hn])
    · have hn : 0 ≤ T * (1 + (s * E) ^ 4) := by positivity
      dsimp only [r]
      exact ht.2.trans (by nlinarith only [hn])
  · intro u
    have hu : |u.val| ≤ (A : ℝ) := abs_le.mpr u.property
    have ht := hfullT (smoothedModel M φ ε) (s * E) hsE henv u.val hu
    simp only [pow_one, Nat.mul_one] at ht
    have : IsProbabilityMeasure (Qε M φ ε u.val k) := (Q_probability _ _ _).2
    have hsupp : ∀ᵐ γ ∂Qε M φ ε u.val k, γ ∈ closedSimplex (n - k.val) :=
      (withDensity_absolutelyContinuous _ _).ae_le (reference_ae_closedSimplex β (n - k.val))
    have hvel := hv M u (Qε M φ ε u.val k) hsupp ht.1
    refine ⟨hvel.1, hcombine _ _ _ ?_ ?_ hvel.2⟩
    · apply hFbound
      have h := hlog (smoothedModel M φ ε) (s * E) hsE henv u.val hu
      have hn : 0 ≤ B * (1 + (s * E) ^ 4) := by positivity
      exact h.trans (by nlinarith only [hn])
    · have hn : 0 ≤ U * (1 + (s * E) ^ 4) := by positivity
      dsimp only [r]
      exact ht.2.trans (by nlinarith only [hn])

end PathLaws.StationaryOCY.BF.Moments

namespace PathLaws.StationaryOCY.BF

/-- One measurable majorant, with every positive moment, controls all
smooth cutoffs and uncut spatial insertions on the window;
R, `LP_logZRL`, `expec_Q`, `pf_uxeps1`, `moll_Dmom`; Z, `lem:mollified-ibp`. -/
theorem cutoff_moment_majorant {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ) :
    ∃ D : PolyModel β n.val → ℝ,
      AEMeasurable D P ∧
      (∀ M, 1 ≤ D M) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun M => D M ^ p) P) ∧
      (∀ M L (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k)
          (Q_L M φ ε A χ hχ L u k) ∧
        |F_L M φ ε A χ hχ L u k| +
          (∫ γ, |velocityε M φ ε u k γ|
            ∂Q_L M φ ε A χ hχ L u k) ≤ D M) ∧
      (∀ M (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k) (Qε M φ ε u k) ∧
        |Fε M φ ε u k| +
          (∫ γ, |velocityε M φ ε u k γ| ∂Qε M φ ε u k) ≤ D M) := by
  classical
  -- A finite sum of deterministic level constants works for every level.
  choose C hC hb using fun k : Fin (n.val + 1) =>
    Moments.uniform_level_bound β φ ε A k
  let c := 1 + ∑ k, C k
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun k _ => (hC k).le)
  have hck (k : Fin (n.val + 1)) : C k ≤ c := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n.val + 1)))) =>
      (hC j).le) (Finset.mem_univ k)
    dsimp only [c]
    linarith only [h]
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : PolyModel β n.val => (polynomialBrownianEnvelope θ M.val.val).toReal
  let D := fun M => 1 + c * E M ^ 8
  have hE (M : PolyModel β n.val) : 1 ≤ E M :=
    (polynomialBrownianEnvelope_bound_provider θ M.val.val M.property.2.ne).1
  have hE0 (M : PolyModel β n.val) : 0 ≤ E M := ENNReal.toReal_nonneg
  -- The polynomial witness is measurable on the actual finite-envelope carrier.
  have hm : Measurable E := by
    apply Measurable.ennreal_toReal
    apply measurable_polynomialBrownianEnvelope_provider θ
    intro i
    exact (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_subtype_coe)
  have hD : Measurable D := measurable_const.add (measurable_const.mul (hm.pow_const 8))
  refine ⟨D, hD.aemeasurable, fun M => le_add_of_nonneg_right (by positivity), ?_, ?_, ?_⟩
  · -- Brownian envelope moments give every positive real moment of D.
    intro p hp
    have hiE := (polynomial_brownian_envelope_moments_provider θ P
      (fun i M => M.val.val i) hB).2 (8 * p) (by positivity)
    have hi : Integrable (fun M => (1 + c) ^ p * E M ^ (8 * p)) P := hiE.const_mul _
    apply hi.mono' ((hD.aemeasurable.pow_const p).aestronglyMeasurable)
    filter_upwards with M
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by dsimp only [D]; positivity) p)]
    have hE8 : 1 ≤ E M ^ 8 := one_le_pow₀ (hE M)
    have hpoint : D M ≤ (1 + c) * E M ^ 8 := by dsimp only [D]; nlinarith only [hE8]
    have h := Real.rpow_le_rpow (show 0 ≤ D M by dsimp only [D]; positivity) hpoint hp.le
    rw [Real.mul_rpow (by positivity) (pow_nonneg (hE0 M) 8),
      ← Real.rpow_natCast (E M) 8, ← Real.rpow_mul (hE0 M)] at h
    exact h
  · intro M L u k
    have h := (hb k M).1 χ hχ L u
    refine ⟨h.1, h.2.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right (hck k) (pow_nonneg (hE0 M) 8)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  · intro M u k
    have h := (hb k M).2 u
    refine ⟨h.1, h.2.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right (hck k) (pow_nonneg (hE0 M) 8)
    exact hh.trans (le_add_of_nonneg_left zero_le_one)

end PathLaws.StationaryOCY.BF
