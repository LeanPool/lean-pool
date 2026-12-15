/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Match.Coupling
import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Finw08
import LeanPool.FPPFluctuations.Curvature.Profile.Rough.Crossings
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
import LeanPool.FPPFluctuations.Curvature.Lower.Angle.Finw08
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Finw08
import LeanPool.FPPFluctuations.CurvatureVariance.Paper.Proofs.Geometry.HitsFirst
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Order.Lattice

/-! A union bound for the repair at one joining column (pl:3198–3200). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP CurvatureVariance.Paper.Proofs.Geometry
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem match_angular_window_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℝ, ∀ n : ℝ, max 1 n₀ ≤ n → ∀ s : ℝ, n ≤ s →
      ∀ t : ℝ, |t| ≤ 5 / 4 → n ^ δ * scaleW μ s t ≤ s / 8 := by
  obtain ⟨γ, C, hγ, hC, hUscale⟩ := scaleU_le_rpow_of_useful F hU P hP μ hμ
  let δ := γ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hl := (tendsto_rpow_neg_atTop hδ).const_mul C
  rw [mul_zero] at hl
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 /
    8)))
  refine ⟨δ, hδ, n₀, fun n hn s hs t ht => ?_⟩
  have hn₁ := (le_max_left 1 n₀).trans hn
  have hs₁ := hn₁.trans hs
  have hspos := zero_lt_one.trans_le hs₁
  have hu := (hUscale t ht).2 s hs₁
  have hw : scaleW μ s t = s * scaleU μ s t := by
    rw [scaleW, scaleU, mul_div_cancel₀ _ hspos.ne']
  have hp := Real.rpow_le_rpow (zero_le_one.trans hn₁) hs hδ.le
  calc
    _ ≤ s ^ δ * scaleW μ s t := mul_le_mul_of_nonneg_right hp (by rw [scaleW]; positivity)
    _ = s * (s ^ δ * scaleU μ s t) := by rw [hw]; ring
    _ ≤ s * (s ^ δ * (C * s ^ (-γ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hspos.le
    _ = s * (C * s ^ (-δ)) := by
      rw [mul_left_comm (s ^ δ), ← Real.rpow_add hspos]
      congr 3
      dsimp [δ]
      ring
    _ ≤ s / 8 := by
      have hh := (hn₀ s ((le_max_right 1 _).trans (hn.trans hs))).le
      linarith only [mul_le_mul_of_nonneg_left hh hspos.le]

private theorem match_abs_height {s : ℝ} (hs : 0 ≤ s) {t : ℝ} (ht : |t| ≤ 5 / 4)
    {j : ℤ} (hj : |(j : ℝ) - t * s| ≤ s / 8) :
    |(j : ℝ)| ≤ 2 * s := by
  have hh := abs_add_le ((j : ℝ) - t * s) (t * s)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hs] at hh
  linarith only [hh, hj, hs, mul_le_mul_of_nonneg_right ht hs]

private theorem match_abs_displacement {n N t : ℝ} (hn : 0 ≤ n) (hN : n ≤ N)
    (ht : |t| ≤ 5 / 4) {y j : ℤ} (hy : |(y : ℝ) - t * n| ≤ n / 8)
    (hj : |(j : ℝ) - t * (n + N)| ≤ (n + N) / 8) :
    |(j : ℝ) - y| ≤ 2 * N := by
  have hnN := hn.trans hN
  have h := abs_add_le (((j : ℝ) - t * (n + N)) - ((y : ℝ) - t * n)) (t * N)
  have he : (j : ℝ) - t * (n + N) - (y - t * n) + t * N = j - y := by ring
  rw [he, abs_mul, abs_of_nonneg hnN] at h
  have hsub := abs_sub_le ((j : ℝ) - t * (n + N)) 0 ((y : ℝ) - t * n)
  simp only [sub_zero, zero_sub, abs_neg] at hsub
  linarith only [h, hsub, hy, hj, hN, hnN, mul_le_mul_of_nonneg_right ht hnN]

private theorem match_measure_finite_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} [Fintype ι] (E : ι → Set Ω) (D : ℝ≥0∞) (hE : ∀ i, P (E i) ≤ D) :
    P (⋃ i, E i) ≤ (Fintype.card ι : ℝ≥0∞) * D := by
  refine (measure_iUnion_le E).trans ?_
  simpa only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
    tsum_le_tsum hE

theorem match_joined_gap_tail_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ n₀ : ℕ, ∀ n N : ℕ, n₀ ≤ n → 2 ≤ n →
      n ≤ N → ∀ t : ℝ, |t| ≤ 5 / 4 →
      let q := deriv (slopeCost μ) t
      P {ω | (corLinearExit 0 (n + N : ℕ) q 0 ω).toReal + 2 * (n : ℝ) ^ (1 / 16 : ℝ) <
        ⨅ y : ℤ, matchJoinedAt n N q (matchStripPair n ω) y} ≤
      ENNReal.ofReal (C * ((n + N : ℕ) : ℝ)^2 * Real.exp (-(c * (n : ℝ) ^ θ))) := by
  obtain ⟨c₁, C₁, θ₁, hc₁, hC₁, hθ₁, hhits⟩ := profile_hits_of_useful F hU P hP μ hμ
  obtain ⟨c₂, C₂, θ₂, hc₂, hC₂, hθ₂, hstrip⟩ :=
    measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ 2
  obtain ⟨δ, hδ, n₀, hwindow⟩ := match_angular_window_of_useful F hU P hP μ hμ
  obtain ⟨κ, hκ, htilt⟩ := exists_abs_deriv_slopeCost_le_of_useful F hU P hP μ hμ (5 / 4)
  let c := min c₁ c₂
  let θ := min (δ * θ₁) (θ₂ / 16)
  refine ⟨c, 2 * C₁ + 50 * C₂, θ, lt_min hc₁ hc₂, by positivity,
    lt_min (mul_pos hδ hθ₁) (by positivity), ⌈max 1 n₀⌉₊, fun n N hn₀ hn hN t ht => ?_⟩
  let S := n + N
  let q := deriv (slopeCost μ) t
  let B := (n : ℝ) ^ δ
  let a := (n : ℝ) ^ (1 / 16 : ℝ)
  let L := Real.exp (-(c * (n : ℝ) ^ θ))
  have hn₀' : max 1 n₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn₀)
  have hn₁ : 1 ≤ (n : ℝ) := (le_max_left _ _).trans hn₀'
  have hnS : n ≤ S := Nat.le_add_right _ _
  have hS : 2 ≤ S := hn.trans hnS
  have hSr : (n : ℝ) ≤ S := by exact_mod_cast hnS
  have hB : 1 ≤ B := Real.one_le_rpow hn₁ hδ.le
  have ha : 1 ≤ a := Real.one_le_rpow hn₁ (by norm_num)
  have hexp₁ : Real.exp (-(c₁ * B ^ θ₁)) ≤ L := by
    rw [show B ^ θ₁ = (n : ℝ) ^ (δ * θ₁) from (Real.rpow_mul (by positivity) _ _).symm]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul
      (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_left _ _))
      (by positivity) hc₁.le))
  have hexp₂ : Real.exp (-(c₂ * a ^ θ₂)) ≤ L := by
    rw [show a ^ θ₂ = (n : ℝ) ^ (θ₂ / 16) by rw [← Real.rpow_mul (by positivity)]; congr 1; ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul
      (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hn₁ (min_le_right _ _))
      (by positivity) hc₂.le))
  let H (s : ℝ) := {ω : Config 1 | ∃ (j : ℤ) (π : (latticeGraph 1).Walk (vtx 0 0) (vtx S j)),
    IsStripWalk 0 S π ∧ reducedCost μ t q ω π = (regFlat μ t q 0 S 0 ω).toReal ∧
    ∃ z ∈ π.support, (z.1 : ℝ) = s ∧ B * scaleW μ s t < |lineOffset t 0 z|}
  have hH (s : ℝ) (hs : (n : ℝ) ≤ s) (hs' : s ≤ S) : P (H s) ≤ ENNReal.ofReal (C₁ * L) := by
    refine (measure_mono ?_).trans ((hhits t ht S (by omega) s (hn₁.trans hs) hs' B hB).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp₁ hC₁.le)))
    rintro ω ⟨j, π, hπ, hmin, z, hz, hzs, hbad⟩
    refine ⟨j, π, Or.inl ⟨hπ, ?_⟩, z, hz, hzs.ge, ?_, hbad⟩
    · simpa only [reducedCost, profileRoot_vtx_origin, sub_zero] using hmin
    · rw [hzs]
      exact le_min (by linarith only [hn₁.trans hs]) hs'
  classical
  let I := Finset.Icc (-(2 * (S : ℤ))) (2 * (S : ℤ))
  let E (u v : Vertex 1) := {ω : Config 1 |
    |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ 2 * ((v.1 - u.1 : ℤ) : ℝ) ∧
    a < (stripTime u.1 v.1 ω u v).toReal - (passageTime ω u v : ℝ)}
  have hE (u v : Vertex 1) (huv : u.1 + 2 ≤ v.1) : P (E u v) ≤ ENNReal.ofReal (C₂ * L) := by
    by_cases h : |((v.2 0 - u.2 0 : ℤ) : ℝ)| ≤ 2 * ((v.1 - u.1 : ℤ) : ℝ)
    · exact (measure_mono (s := E u v) (fun _ hw => hw.2)).trans
        ((hstrip u v huv h a ha).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp₂ hC₂.le)))
    · have he : E u v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hw => h hw.1
      rw [he, measure_empty]
      exact zero_le
  let E₁ (y : I) := E (vtx 0 0) (vtx n y)
  let E₂ (ij : I × I) := E (vtx n ij.1) (vtx S ij.2)
  have hE₁ := match_measure_finite_union P E₁ _ (fun y => hE _ _ (by change (0 : ℤ) + 2 ≤ n; omega))
  have hE₂ := match_measure_finite_union P E₂ _ (fun ij => hE _ _ (by
    change (n : ℤ) + 2 ≤ S
    dsimp [S]
    omega))
  have hIc : (Fintype.card I : ℝ) ≤ 5 * S := by
    have hcI := Int.card_Icc_of_le (a := -(2 * (S : ℤ))) (b := 2 * (S : ℤ)) (by omega)
    have hcard : Fintype.card I = 4 * S + 1 := by
      rw [Fintype.card_coe]
      change (I.card : ℤ) = _ at hcI
      omega
    rw [hcard]
    push_cast
    linarith only [show (2 : ℝ) ≤ S by exact_mod_cast hS]
  let Z := H n ∪ H S ∪ ((⋃ y, E₁ y) ∪ ⋃ y, E₂ y)
  have hZ : P Z ≤ ENNReal.ofReal ((2 * C₁ + 50 * C₂) * (S : ℝ)^2 * L) := by
    refine (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (hH n le_rfl hSr) (hH S hSr le_rfl)))
      ((measure_union_le _ _).trans (add_le_add hE₁ hE₂))) |>.trans ?_
    have hcard : ((Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2) ≤ 50 * (S : ℝ)^2 := by
      have hS₁ : (1 : ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by omega)
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hIc 2
      nlinarith only [hIc, hh, mul_nonneg (show 0 ≤ (S : ℝ) from by positivity) (sub_nonneg.mpr
        hS₁)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, Fintype.card_prod, Nat.cast_mul,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤
        (_ : ℝ) * _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hSS : 1 ≤ (S : ℝ)^2 := one_le_pow₀ (hn₁.trans hSr)
    have h1 := mul_le_mul_of_nonneg_left hSS (show 0 ≤ 2 * C₁ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcard hC₂.le
    calc
      _ = (2 * C₁ + ((Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2) * C₂) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [h1, h2]) (Real.exp_nonneg _)
  have htrans := IsIIDWeights.measurePreserving_translate hP (vtx n 0)
  have hf := ae_all_iff.mpr fun y => htrans.quasiMeasurePreserving.ae
    (match_exit_finite_of_useful F hU P hP μ hμ t q κ hκ (htilt t ht) N (hn.trans hN) y)
  have hlow := match_joined_ae_lower_of_useful F hU P hP μ hμ t q κ hκ (htilt t ht) n N hn
    (hn.trans hN)
  refine (measure_mono_ae ?_).trans hZ
  filter_upwards [hf, hlow, rough_regFlat_ae_attained F hU P hP μ hμ t q κ hκ (htilt t ht) S hS 0]
    with ω hfinite hlower ⟨hb, htop, j, π, hπ, hmin⟩ hbad
  by_contra hw
  obtain ⟨i, hi, _, hic, _⟩ := exists_find?_eq_getVert π
    (show (0 : ℤ) ≤ n by omega) (show (n : ℤ) ≤ S by exact_mod_cast hnS)
  let y := (π.getVert i).2 0
  have hv : π.getVert i = vtx n y := by
    apply Prod.ext hic
    funext l
    fin_cases l
    rfl
  have hloc (z : Vertex 1) (hz : z ∈ π.support) (s : ℝ) (hcol : (z.1 : ℝ) = s)
      (hs : (n : ℝ) ≤ s) (hHs : H s ⊆ Z) :
      |lineOffset t 0 z| ≤ s / 8 :=
    (le_of_not_gt (fun h => hw (hHs ⟨j, π, hπ, hmin, z, hz, hcol, h⟩))).trans
      (hwindow n hn₀' s hs t ht)
  have hy : |(y : ℝ) - t * n| ≤ (n : ℝ) / 8 := by
    have h := hloc (π.getVert i) (π.getVert_mem_support i) n (by exact_mod_cast hic)
      le_rfl (fun _ hm => Or.inl (Or.inl hm))
    rw [hv] at h
    simpa only [lineOffset, vtx, sub_zero, Int.cast_natCast] using h
  have hj : |(j : ℝ) - t * ((n : ℝ) + N)| ≤ ((n : ℝ) + N) / 8 := by
    have h := hloc (vtx S j) π.end_mem_support S (by simp [vtx])
      hSr (fun _ hm => Or.inl (Or.inr hm))
    simpa only [lineOffset, vtx, sub_zero, Int.cast_natCast, Int.cast_add, S, Nat.cast_add] using h
  have hmem {j : ℤ} (hj : |(j : ℝ)| ≤ 2 * (S : ℝ)) : j ∈ I := by
    obtain ⟨hl, hh⟩ := abs_le.mp hj
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hyI : y ∈ I := hmem ((match_abs_height (Nat.cast_nonneg _) ht hy).trans
    (mul_le_mul_of_nonneg_left hSr (by norm_num)))
  have hjI : j ∈ I := hmem (by
    simpa only [S, Nat.cast_add] using match_abs_height (by positivity) ht hj)
  have h₁ : (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ≤
      (passageTime ω (vtx 0 0) (vtx n y) : ℝ) + a := by
    have hangle := match_abs_height (Nat.cast_nonneg _) ht hy
    by_contra hh
    apply hw
    refine Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨y, hyI⟩, ?_⟩))
    refine ⟨by simpa only [vtx, sub_zero, Int.cast_natCast] using hangle, ?_⟩
    change a < (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal - (passageTime ω (vtx 0 0) (vtx n y) :
      ℝ)
    exact lt_sub_iff_add_lt.mpr (by simpa only [add_comm] using lt_of_not_ge hh)
  have h₂ : (stripTime n S ω (vtx n y) (vtx S j)).toReal ≤
      (passageTime ω (vtx n y) (vtx S j) : ℝ) + a := by
    have hangle := match_abs_displacement (Nat.cast_nonneg n) (by exact_mod_cast hN) ht hy hj
    by_contra hh
    apply hw
    refine Or.inr (Or.inr (mem_iUnion.mpr ⟨(⟨y, hyI⟩, ⟨j, hjI⟩), ?_⟩))
    refine ⟨by simpa only [vtx, S, Nat.cast_add, add_sub_cancel_left, Int.cast_sub,
      Int.cast_natCast]
      using hangle, ?_⟩
    change a < (stripTime n S ω (vtx n y) (vtx S j)).toReal - (passageTime ω (vtx n y) (vtx S j) :
      ℝ)
    exact lt_sub_iff_add_lt.mpr (by simpa only [add_comm] using lt_of_not_ge hh)
  have hreal : (corLinearExit 0 S q 0 ω).toReal = (walkCost ω π : ℝ) - q * j := by
    rw [corLinearExit_eq_regFlat_add μ t q S (by omega),
      EReal.toReal_add htop.ne hb.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, ← hmin]
    simp only [reducedCost, tangentLine, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, vtx,
      sub_zero, Int.cast_natCast]
    ring
  have hh := match_joinedAt_le_of_walk (hn.trans hN) q a ω y j π i hv (hfinite y).1 h₁ h₂
  have hle := (ciInf_le (show BddBelow (range (matchJoinedAt n N q (matchStripPair n ω))) from
    ⟨_, by rintro _ ⟨y, rfl⟩; exact hlower y⟩) y).trans hh
  rw [← hreal] at hle
  exact (not_lt_of_ge hle) hbad

end FPPCurvature
