/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.ExpectedDerivative

/-! # Mollified IBP -/

@[expose] public section

/-!
# Removing the cutoff from the level-zero noise identity

The fixed-scale noise has a square-integrable Brownian-envelope bound.
Together with the common free-energy majorant this permits dominated
convergence in Z's `eq:white-noise-kernel`, as in pinned ZH-E6 (35)–(38).
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Removal

/-- Fixed-scale noise has a finite second moment by the compact convolution
kernel and the Brownian envelope; pinned ZH-E6 (3)–(4). -/
theorem integrable_noise_sq {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (i : Fin (n.val + 1)) (x : ℝ) :
    Integrable (fun M => noiseε M φ ε i x ^ (2 : ℕ)) P := by
  let ep : StationaryOneLevel.PositiveReal := ⟨ε.val, ε.property.1⟩
  let d : ℝ → ℝ := fun r => (ε.val⁻¹) ^ 2 * deriv φ.toFun (r / ε.val)
  obtain ⟨_, _, hdc, hdcont, _⟩ :=
    StationaryOneLevel.mollifier_kernel_calculus φ.toFun (mollifier_domain φ) ep
  -- The accepted convolution derivative identifies the noise with this compact kernel.
  have hnoise (M : PolyModel β n.val) :
      noiseε M φ ε i x = ∫ r, d r * M.val.val i (x - r) := by
    have heq : (fun u => (smoothedModel M φ ε).val i u) =
        (fun u => ∫ r, StationaryOneLevel.smoothingIntegrand φ.toFun ep
          (fun _ v => M.val.val i v) 0 u r) := by
      funext u
      exact (mollification_change_variable M.val.val i φ.toFun (mollifier_domain φ) ep u).2.2.symm
    change deriv (fun u => (smoothedModel M φ ε).val i u) x = _
    rw [heq, ((StationaryOneLevel.continuous_mollification_provider φ.toFun
      (mollifier_domain φ) ep).2.2.2 (fun _ => M.val.val i) 0 x).deriv]
    have hs := integral_sub_left_eq_self (fun r => d r * M.val.val i (x - r)) volume x
    simpa only [sub_sub_cancel, d, ep, StationaryOneLevel.slopeIntegrand] using hs
  have hc : Continuous (fun z : PolyModel β n.val × ℝ =>
      d z.2 * z.1.val.val i (x - z.2)) := by
    have hp : Continuous (fun z : PolyModel β n.val × ℝ => z.1.val.val i) :=
      (continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
    exact (hdcont.comp continuous_snd).mul (hp.eval (continuous_const.sub continuous_snd))
  have hnm : Measurable (fun M : PolyModel β n.val => noiseε M φ ε i x) := by
    simp_rw [hnoise]
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  -- The original polynomial envelope dominates every path evaluation in the kernel.
  let E := fun M : PolyModel β n.val =>
    (polynomialBrownianEnvelope ⟨3 / 4, by norm_num, by norm_num⟩ M.val.val).toReal
  let b := fun r : ℝ => |d r| * (1 + |x - r| ^ (3 / 4 : ℝ))
  have hdabs : HasCompactSupport (fun r => |d r|) := by
    simpa only [Real.norm_eq_abs] using hdc.norm
  have hp : Continuous (fun r : ℝ => 1 + |x - r| ^ (3 / 4 : ℝ)) :=
    continuous_const.add ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).comp
      (continuous_const.sub continuous_id).abs)
  have hbi : Integrable b :=
    (hdcont.abs.mul hp).integrable_of_hasCompactSupport hdabs.mul_right
  let C := ∫ r, b r
  have hC : 0 ≤ C := integral_nonneg fun r =>
    mul_nonneg (abs_nonneg _) (by positivity)
  have hbound (M : PolyModel β n.val) : |noiseε M φ ε i x| ≤ C * E M := by
    rw [hnoise]
    have hb := norm_integral_le_of_norm_le (hbi.const_mul (E M))
      (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (polynomial_bound M i (x - r))
          (abs_nonneg (d r))).trans_eq (by dsimp only [E, b]; ring))
    rw [integral_const_mul] at hb
    simpa only [Real.norm_eq_abs, mul_comm, C] using hb
  have hE2 : Integrable (fun M => E M ^ (2 : ℕ)) P := by
    simpa only [Real.rpow_two] using
      (polynomial_brownian_envelope_moments_provider
        ⟨3 / 4, by norm_num, by norm_num⟩ P (fun i M => M.val.val i) hB).2 2 (by norm_num)
  apply (hE2.const_mul (C ^ (2 : ℕ))).mono' (hnm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun M => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := pow_le_pow_left₀ (abs_nonneg (noiseε M φ ε i x)) (hbound M) 2
    rw [sq_abs, mul_pow] at hb
    exact hb

end PathLaws.StationaryOCY.BF.Removal

namespace PathLaws.StationaryOCY.BF

open Removal

/-- Removing the absolute terminal cutoff gives the level-zero noise
integration-by-parts identity; Z, `eq:white-noise-kernel`,
pinned ZH-E6 (35)–(38). -/
theorem noise_ibp_of_deps
    (_hspatial : ∀ {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)),
    (∀ x : ℝ,
      Integrable (velocityε M φ ε x k) (Qε M φ ε x k) ∧
      HasDerivAt (fun u => Fε M φ ε u k)
        (∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) x) ∧
    Continuous (fun x : ℝ =>
      ∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k))
    (hmoment : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ),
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
          (∫ γ, |velocityε M φ ε u k γ| ∂Qε M φ ε u k) ≤ D M))
    (hlocal : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → Set.Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m)
    (x : Set.Icc (-(A : ℝ)) A),
    Integrable (fun M => noiseε M φ ε 0 x *
      f.val (Fvec_L M φ ε A χ hχ L y k)) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
        (if k j = 0 then J_L M φ ε A χ hχ L x (y j) else 0)) P) ∧
    (∫ M, noiseε M φ ε 0 x *
      f.val (Fvec_L M φ ε A χ hχ L y k) ∂P) =
      ∑ j, ∫ M,
        testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
          (if k j = 0 then J_L M φ ε A χ hχ L x (y j) else 0) ∂P) :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : ℝ),
    Integrable (fun M => noiseε M φ ε 0 x *
      f.val (Fvecε M φ ε y k)) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvecε M φ ε y k) *
        (if k j = 0 then Jε M φ ε x (y j) else 0)) P) ∧
    (∫ M, noiseε M φ ε 0 x * f.val (Fvecε M φ ε y k) ∂P) =
      ∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        (if k j = 0 then Jε M φ ε x (y j) else 0) ∂P := by
  intro β n P _ hB hind φ ε m hm y k f x
  classical
  obtain ⟨χ, hχ⟩ := StationaryOneLevel.exists_cutoff_profile_provider
  let A : ℝ≥0 := ⟨|x| + ∑ j, |y j| + 2, by positivity⟩
  have hx : x ∈ Icc (-(A : ℝ)) A := by
    have hs : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg (y j)
    change -(|x| + ∑ j, |y j| + 2) ≤ x ∧ x ≤ |x| + ∑ j, |y j| + 2
    constructor <;> linarith only [hs, neg_abs_le x, le_abs_self x]
  have hy (j : Fin m) : y j ∈ Icc (-(A : ℝ)) A := by
    have hs := Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
    change -(|x| + ∑ i, |y i| + 2) ≤ y j ∧ y j ≤ |x| + ∑ i, |y i| + 2
    constructor <;> linarith only [hs, abs_nonneg x, neg_abs_le (y j), le_abs_self (y j)]
  let yg := fun j => (⟨y j, hy j⟩ : Icc (-(A : ℝ)) A)
  let xg : Icc (-(A : ℝ)) A := ⟨x, hx⟩
  let L : ℕ → StationaryOneLevel.CutoffScale A := fun r =>
    ⟨(r : ℝ) + (A + 2), by have := Nat.cast_nonneg (α := ℝ) r; linarith⟩
  have hL : Tendsto L atTop (Filter.comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop :
      Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop).atTop_add
        (tendsto_const_nhds (x := (A : ℝ) + 2)))
  let v := fun r (M : PolyModel β n.val) => noiseε M φ ε 0 x *
    f.val (Fvec_L M φ ε A χ hχ (L r) yg k)
  let w := fun r (M : PolyModel β n.val) j =>
    testPartial f j (Fvec_L M φ ε A χ hχ (L r) yg k) *
      (if k j = 0 then J_L M φ ε A χ hχ (L r) xg (yg j) else 0)
  have hcut (r : ℕ) := hlocal P hB hind φ ε A χ hχ (L r) hm yg k f xg
  -- Equation (35): all the test factors converge with the marked free energies.
  have hvec (M : PolyModel β n.val) :
      Tendsto (fun r => Fvec_L M φ ε A χ hχ (L r) yg k) atTop
        (𝓝 (Fvecε M φ ε y k)) :=
    tendsto_pi_nhds.mpr fun j => cutoff_free_energy_tendsto M φ ε A χ hχ L hL (yg j) (k j)
  obtain ⟨D, _, hD1, hDp, hcutbound, _⟩ := hmoment P hB φ ε A χ hχ
  obtain ⟨C, hC, hgrowth, hpartial⟩ := test_growth f
  have hD0 (M : PolyModel β n.val) : 0 ≤ D M := zero_le_one.trans (hD1 M)
  have hFb (r : ℕ) (M : PolyModel β n.val) (j : Fin m) :
      |F_L M φ ε A χ hχ (L r) (yg j) (k j)| ≤ D M := by
    have hb := (hcutbound M (L r) (yg j) (k j)).2
    have hn : 0 ≤ ∫ γ, |velocityε M φ ε (yg j) (k j) γ|
        ∂Q_L M φ ε A χ hχ (L r) (yg j) (k j) := integral_nonneg fun _ => abs_nonneg _
    linarith only [hb, hn]
  have hTb (r : ℕ) (M : PolyModel β n.val) :
      |f.val (Fvec_L M φ ε A χ hχ (L r) yg k)| ≤ 2 * C * D M := by
    have hnorm : ‖Fvec_L M φ ε A χ hχ (L r) yg k‖ ≤ D M :=
      (pi_norm_le_iff_of_nonneg (hD0 M)).mpr (hFb r M)
    have hb := (hgrowth (Fvec_L M φ ε A χ hχ (L r) yg k)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hnorm) hC)
    have hd := mul_le_mul_of_nonneg_left (hD1 M) hC
    linarith only [hb, hd]
  -- A square-integrable noise and D give an integrable product majorant.
  have hD2 : Integrable (fun M => D M ^ (2 : ℕ)) P := by
    simpa only [Real.rpow_two] using hDp 2 (by norm_num)
  have hnoise := integrable_noise_sq P hB φ ε 0 x
  have hleft := dominated_limit P v
    (fun M => noiseε M φ ε 0 x * f.val (Fvecε M φ ε y k))
    (fun M => C * (noiseε M φ ε 0 x ^ (2 : ℕ) + D M ^ (2 : ℕ)))
    (fun r => (hcut r).1.aestronglyMeasurable) ((hnoise.add hD2).const_mul C)
    (fun r M => by
      dsimp only [v]
      rw [abs_mul]
      have hb := mul_le_mul_of_nonneg_left (hTb r M) (abs_nonneg (noiseε M φ ε 0 x))
      have hs := mul_nonneg hC (sq_nonneg (|noiseε M φ ε 0 x| - D M))
      rw [sub_sq, sq_abs] at hs
      nlinarith only [hb, hs])
    (fun M => tendsto_const_nhds.mul
      (f.property.1.continuous.tendsto _ |>.comp (hvec M)))
  -- The first-jump kernel is bounded by one and converges with the cutoff law.
  have hw (j : Fin m) : Integrable
      (fun M => testPartial f j (Fvecε M φ ε y k) *
        (if k j = 0 then Jε M φ ε x (y j) else 0)) P ∧
      Tendsto (fun r => ∫ M, w r M j ∂P) atTop
        (𝓝 (∫ M, testPartial f j (Fvecε M φ ε y k) *
          (if k j = 0 then Jε M φ ε x (y j) else 0) ∂P)) := by
    apply dominated_limit P (fun r M => w r M j) _
      (fun _ => C) (fun r => ((hcut r).2.1 j).aestronglyMeasurable) (integrable_const _)
    · intro r M
      have hKb : |if k j = 0 then J_L M φ ε A χ hχ (L r) xg (yg j) else 0| ≤ 1 := by
        split
        · exact cutoff_noise_kernel_bound (smoothedModel M φ ε) (primitiveε φ ε)
            A χ hχ (L r) xg (yg j)
        · norm_num
      dsimp only [w]
      rw [abs_mul]
      exact (mul_le_mul (hpartial j _) hKb (abs_nonneg _) hC).trans_eq (mul_one C)
    · intro M
      by_cases hj : k j = 0
      · simp only [w, ite_eq_left hj]
        exact (((f.property.1.continuous_fderiv one_ne_zero).clm_apply
          (continuous_const (y := Pi.single j 1))).tendsto _ |>.comp (hvec M)).mul
            (cutoff_noise_kernel_tendsto (smoothedModel M φ ε) (primitiveε φ ε)
              A χ hχ L hL xg (yg j))
      · simp only [w, ite_eq_right hj, mul_zero]
        exact tendsto_const_nhds
  -- Equation (38): pass the finite-cutoff noise identity to expectations.
  have hright := tendsto_finsetSum Finset.univ (fun j _ => (hw j).2)
  have he := tendsto_nhds_unique (hleft.2.congr (fun r => (hcut r).2.2)) hright
  exact ⟨hleft.1, fun j => (hw j).1, he⟩

end PathLaws.StationaryOCY.BF
