/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Record.Defs
public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Curvature.Profile.MeanExcess.Large
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Symm
import LeanPool.FPPFluctuations.Curvature.Natural.Swap.Symmetry
import LeanPool.FPPFluctuations.Curvature.Upper.Theorem.Useful
import LeanPool.FPPFluctuations.Lattice.Curv
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.MeanBasic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
import Mathlib.Data.Set.Finite.Lemmas

/-! The mean excess and standard deviation are uniformly comparable at every nonzero vertex. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
  CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

private theorem meanExcess_swap_center (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (a b : ℤ) :
    μ.val (point (vtx a b)) = μ.val (point (vtx |b| |a|)) := by
  have hpoint (i j : ℤ) : point (vtx i j) = pt2 (i : ℝ) (j : ℝ) := by
    apply ptCoord_injective
    funext k
    cases k <;> rfl
  rw [hpoint, hpoint, Int.cast_abs, Int.cast_abs,
    timeConstant_pt2_abs F P hP μ hμ a b, timeConstant_swap F P hP μ hμ]

private theorem meanExcess_unit_chart (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (z : Vertex 1) (hz : z ≠ 0) :
    ∃ (n : ℕ) (y : ℤ), 1 ≤ n ∧ 0 ≤ y ∧ y ≤ n ∧
      IdentDistrib (fun ω => (passageTime ω 0 z : ℝ))
        (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P P ∧
      μ.val (point z) = μ.val (point (vtx n y)) := by
  let a := z.1
  let b := z.2 0
  have hzv : z = vtx a b := by
    apply Prod.ext
    · rfl
    · funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hz (by rw [hzv, h.1, h.2]; rfl)
  have halaw := passageTime_vtx_swap_identDistrib F P hP a b
  have hac := meanExcess_swap_center F P hP μ hμ a b
  rw [hzv]
  by_cases hab : |a| ≤ |b|
  · have hb : 1 ≤ b.natAbs := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      rcases hne with ha | hb
      · have ha' : 0 < |a| := abs_pos.mpr ha
        exact (show 1 ≤ |a| by omega).trans hab
      · have hb' : 0 < |b| := abs_pos.mpr hb
        omega
    refine ⟨b.natAbs, |a|, hb, abs_nonneg _, ?_, ?_, ?_⟩
    · simpa only [Int.natCast_natAbs] using hab
    · simpa only [Int.natCast_natAbs] using halaw
    · simpa only [Int.natCast_natAbs] using hac
  · have ha : 1 ≤ a.natAbs := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      have hb₀ : 0 ≤ |b| := abs_nonneg _
      omega
    refine ⟨a.natAbs, |b|, ha, abs_nonneg _, ?_, ?_, ?_⟩
    · simpa only [Int.natCast_natAbs] using (le_of_not_ge hab)
    · simpa only [Int.natCast_natAbs, abs_abs] using
        halaw.trans (passageTime_vtx_swap_identDistrib F P hP |b| |a|)
    · simpa only [Int.natCast_natAbs, abs_abs] using
        hac.trans (meanExcess_swap_center F P hP μ hμ |b| |a|)

/-- d:positive, last sentence (pl:2405 and pl:2422), conditional on the published
flat mean and natural scale estimates. -/
theorem meanExcess_asymp_sd_passageTime_of_useful_of_inputs
    (h_flat_mean_variance_moments_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
            (∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
              (∀ᵐ ω ∂P, ∃ y : ℤ, regFlat μ t (deriv (slopeCost μ) t) a a' x ω =
                  regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ∧
                regStripCost μ t (deriv (slopeCost μ) t) a a' x y ω ≠ ⊤) ∧
              Integrable (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P ∧
              c * scaleR μ s t ≤ ∫ ω, (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal ∂P ∧
              ENNReal.ofReal (c * scaleR μ s t ^ 2) ≤
                evariance (fun ω => (regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal) P) ∧
            ∀ l : ℝ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
              ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, N ≤ s → ∀ a a' x : ℤ, |a' - a| = s →
                Integrable (fun ω => |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l) P
                ∧
                ∫ ω, |(regFlat μ t (deriv (slopeCost μ) t) a a' x ω).toReal| ^ l ∂P ≤
                  C * scaleR μ s t ^ l)
    (h_evariance_passageTime_scaleR_bounds : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
          P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ n : ℕ, 1 ≤ n →
            MemLp (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) 2 P ∧
            ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
                evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
            evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
                ENNReal.ofReal ((C * scaleR μ n t) ^ 2))
    (h_envelopeB_le_mul_scaleR : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hF : UsefulLaw F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ K → ∀ s : ℝ, 1 ≤ s →
            envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights
          P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
          ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
            c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
            scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
            c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : Vertex 1, z ≠ 0 →
      Integrable (fun ω => (passageTime ω 0 z : ℝ) ^ 2) P ∧
      0 < variance (fun ω => (passageTime ω 0 z : ℝ)) P ∧
      c * Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P) ≤
        (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ∧
      (∫ ω, (passageTime ω 0 z : ℝ) ∂P) - μ.val (point z) ≤
        C * Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P) := by
  obtain ⟨g, hg, hgrow⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  have grow (t : ℝ) (ht : |t| ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
      g * (n : ℝ) ^ (1 / 4 : ℝ) ≤ scaleR μ n t :=
    (hgrow t ht 1 n le_rfl (by exact_mod_cast hn)).2.2
  obtain ⟨d, D, hd, hD, hvar⟩ := h_evariance_passageTime_scaleR_bounds F hU P hP μ hμ 1 le_rfl
  obtain ⟨B, hB, henv⟩ := h_envelopeB_le_mul_scaleR F hU P hP μ hμ 1 le_rfl
  obtain ⟨A, hA, hupp⟩ := passageTime_moments_le_envelopeB F hU P hP μ hμ
    (1 / 10) (by norm_num) (by norm_num) 1
  obtain ⟨a, ha, N, hN, hflat, _⟩ := h_flat_mean_variance_moments_of_useful F hU P hP μ hμ
  obtain ⟨M, hM, hlarge⟩ := meanExcess_flat_mean_transfer F hU P hP μ hμ ha hg hN grow (by
    intro t ht n hn
    obtain ⟨hattain, hint, hmean, _⟩ := hflat t (ht.trans (by norm_num)) n hn 0 n 0 (by
      rw [sub_zero, abs_of_nonneg (Int.natCast_nonneg n)])
    refine ⟨?_, hint, hmean⟩
    filter_upwards [hattain] with ω hw
    obtain ⟨j, hj, _⟩ := hw
    exact ⟨j, hj⟩)
  let excess (z : Vertex 1) := meanTime P z - μ.val (point z)
  let sd (z : Vertex 1) := Real.sqrt (variance (fun ω => (passageTime ω 0 z : ℝ)) P)
  have chart (n : ℕ) (hn : 1 ≤ n) (y : ℤ) (hy₀ : 0 ≤ y) (hy : y ≤ n) :
      MemLp (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) 2 P ∧
      0 < sd (vtx n y) ∧
      (M ≤ n → a / (2 * D) * sd (vtx n y) ≤ excess (vtx n y)) ∧
      excess (vtx n y) ≤ (A * B / d) * sd (vtx n y) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos := zero_lt_one.trans_le hnR
    have hyR : |(y : ℝ)| ≤ n := by
      rw [abs_of_nonneg (by exact_mod_cast hy₀ : 0 ≤ (y : ℝ))]
      exact_mod_cast hy
    let t := (y : ℝ) / n
    have ht : |t| ≤ 1 := by
      dsimp [t]
      rwa [abs_div, abs_of_pos hnpos, div_le_one hnpos]
    have hround : round ((n : ℝ) * t) = y := by
      dsimp [t]
      rw [mul_div_cancel₀ _ hnpos.ne', round_intCast]
    have hR : 0 < scaleR μ n t :=
      (mul_pos hg (Real.rpow_pos_of_pos hnpos _)).trans_le (grow t ht n hn)
    obtain ⟨hp, hlo, hhi⟩ := hvar t ht n hn
    rw [hround] at hp hlo hhi
    rw [← ofReal_variance hp, ENNReal.ofReal_le_ofReal_iff (variance_nonneg _ _)] at hlo
    rw [← ofReal_variance hp, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hhi
    have hsdlo : d * scaleR μ n t ≤ sd (vtx n y) := by
      simpa only [Real.sqrt_sq (mul_nonneg hd.le hR.le)] using Real.sqrt_le_sqrt hlo
    have hsdhi : sd (vtx n y) ≤ D * scaleR μ n t := by
      simpa only [Real.sqrt_sq (mul_nonneg hD.le hR.le)] using Real.sqrt_le_sqrt hhi
    refine ⟨hp, (mul_pos hd hR).trans_le hsdlo, ?_, ?_⟩
    · intro hnM
      have hh := hlarge n hnM y hyR
      change a / (2 * D) * sd (vtx n y) ≤
        meanTime P (vtx n y) - μ.val (point (vtx n y))
      rw [norm_point_vtx_eq_mul_slopeCost μ n hn y]
      calc
        _ ≤ a / (2 * D) * (D * scaleR μ n t) :=
          mul_le_mul_of_nonneg_left hsdhi (by positivity)
        _ = a / 2 * scaleR μ n t := by field_simp
        _ ≤ _ := hh
    · obtain ⟨_, hmoment, _⟩ := hupp n hn y (by simpa only [one_mul] using hyR)
      have hdev : excess (vtx n y) ≤
          ∫ ω, |(passageTime ω 0 (vtx n y) : ℝ) - n * slopeCost μ t| ∂P := by
        have hI := hp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hsub := hI.sub (integrable_const (n * slopeCost μ t))
        have hm := integral_mono hsub hsub.abs (fun ω => le_abs_self _)
        rw [integral_sub' hI (integrable_const _)] at hm
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
        change meanTime P (vtx n y) - μ.val (point (vtx n y)) ≤ _
        rw [norm_point_vtx_eq_mul_slopeCost μ n hn y]
        exact hm
      calc
        _ ≤ A * envelopeB μ (1 / 10) 1 n t := hdev.trans hmoment
        _ ≤ A * (B * scaleR μ n t) := mul_le_mul_of_nonneg_left (henv t ht n hnR) hA.le
        _ = (A * B / d) * (d * scaleR μ n t) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsdlo (by positivity)
  have hpos (n : ℕ) (hn : 1 ≤ n) (y : ℤ) (hy₀ : 0 ≤ y) (hy : y ≤ n) :
      0 < excess (vtx n y) := by
    have hMpos : 0 < M := by omega
    have hMn : M ≤ M * n := Nat.le_mul_of_pos_right _ (by omega)
    have hMy : (M : ℤ) * y ≤ ((M * n : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg M)
    obtain ⟨_, hsd, hlam, _⟩ :=
      chart (M * n) (by omega) ((M : ℤ) * y) (by positivity) hMy
    have hbig := (mul_pos (show 0 < a / (2 * D) by positivity) hsd).trans_le (hlam hMn)
    have hv : M • vtx n y = vtx (M * n : ℕ) ((M : ℤ) * y) := by
      apply Prod.ext
      · change M • (n : ℤ) = ((M * n : ℕ) : ℤ)
        rw [nsmul_eq_mul, Nat.cast_mul]
      · funext i
        change M • y = (M : ℤ) * y
        rw [nsmul_eq_mul]
    have hsub := meanTime_nsmul_le (IsIIDWeights.measurePreserving_translate hP) (by
      obtain ⟨b, hb, he⟩ := hU.exp_moment
      exact IsIIDWeights.integrable_passageTime hP (integrable_coe_of_exp hb he)) M (vtx n y)
    have hhom : μ.val (point (M • vtx n y)) = (M : ℝ) * μ.val (point (vtx n y)) := by
      rw [point_nsmul, map_smul_eq_mul, Real.norm_natCast]
    rw [← hv] at hbig
    change 0 < meanTime P (M • vtx n y) - μ.val (point (M • vtx n y)) at hbig
    rw [hhom] at hbig
    have hmul : 0 < (M : ℝ) * excess (vtx n y) := hbig.trans_le (by
      dsimp only [excess]
      rw [mul_sub]
      exact sub_le_sub_right hsub _)
    exact pos_of_mul_pos_right hmul (Nat.cast_nonneg M)
  let S : Set (ℕ × ℤ) := {p | 1 ≤ p.1 ∧ p.1 < M ∧ 0 ≤ p.2 ∧ p.2 ≤ (p.1 : ℤ)}
  have hfin : S.Finite := by
    refine ((finite_Icc (1 : ℕ) M).prod (finite_Icc (0 : ℤ) (M : ℤ))).subset ?_
    rintro ⟨n, y⟩ ⟨hn, hnM, hy₀, hy⟩
    exact ⟨⟨hn, hnM.le⟩, ⟨hy₀, hy.trans (by exact_mod_cast hnM.le)⟩⟩
  let ratio (p : ℕ × ℤ) := excess (vtx p.1 p.2) / sd (vtx p.1 p.2)
  obtain ⟨p, hp, hpmin⟩ := Set.exists_min_image S ratio hfin
    (show S.Nonempty from ⟨(1, 0), le_rfl, by omega, le_rfl, by norm_num⟩)
  obtain ⟨hp₁, _, hp₂, hp₃⟩ := hp
  have hratio : 0 < ratio p :=
    div_pos (hpos p.1 hp₁ p.2 hp₂ hp₃) (chart p.1 hp₁ p.2 hp₂ hp₃).2.1
  let c := min (a / (2 * D)) (ratio p)
  refine ⟨c, A * B / d, lt_min (by positivity) hratio, by positivity, fun z hz => ?_⟩
  obtain ⟨n, y, hn, hy₀, hy, hlaw, hcenter⟩ := meanExcess_unit_chart F P hP μ hμ z hz
  obtain ⟨hint, hsd, hlow, hhigh⟩ := chart n hn y hy₀ hy
  have hbound : c * sd (vtx n y) ≤ excess (vtx n y) := by
    by_cases hnM : M ≤ n
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) hsd.le).trans (hlow hnM)
    · have h := (min_le_right (a / (2 * D)) (ratio p)).trans
        (hpmin (n, y) ⟨hn, by omega, hy₀, hy⟩)
      exact (le_div_iff₀ hsd).mp h
  have hv : 0 < variance (fun ω => (passageTime ω 0 (vtx n y) : ℝ)) P :=
    Real.sqrt_pos.mp hsd
  refine ⟨(hlaw.memLp_iff.mpr hint).integrable_sq, hlaw.variance_eq ▸ hv, ?_, ?_⟩
  · rw [hlaw.variance_eq, hlaw.integral_eq, hcenter]
    exact hbound
  · rw [hlaw.variance_eq, hlaw.integral_eq, hcenter]
    exact hhigh

end FPPCurvature
