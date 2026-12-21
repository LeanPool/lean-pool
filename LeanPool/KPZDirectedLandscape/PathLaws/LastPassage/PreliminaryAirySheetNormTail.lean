/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetTightness

/-! # Preliminary airy sheet norm tail -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace PathLaws.DL

private theorem modulus_bound {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.sqrt t * (1 + |Real.log t|) ^ ((2 : ℝ)/3) ≤ 5 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hp : t ^ ((1 : ℝ)/4) ≤ 1 := Real.rpow_le_one ht.le ht₁ (by norm_num)
  have hlog := Real.abs_log_mul_self_rpow_lt t (1/4) ht ht₁ (by norm_num)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _)] at hlog
  have hlog' : |Real.log t| * t ^ ((1 : ℝ)/4) ≤ 4 := by linarith
  have hs : Real.sqrt t = t ^ ((1 : ℝ)/4) * t ^ ((1 : ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  calc
    _ ≤ Real.sqrt t * (1 + |Real.log t|) := by
      gcongr
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (Real.log t)])
          (by norm_num : (2 : ℝ)/3 ≤ 1))
    _ = t ^ ((1 : ℝ)/4) * (t ^ ((1 : ℝ)/4) + |Real.log t| * t ^ ((1 : ℝ)/4)) := by
      rw [hs]
      ring
    _ ≤ 1 * 5 := mul_le_mul hp (by linarith only [hp, hlog']) (by positivity) (by norm_num)
    _ = 5 := by norm_num

/-- DOV L:Sn-tight: E:Sn-m supplies the point tail. The modulus input is the
accepted normalized logarithmic modulus with exponent 2/3, an approved correction
to the printed E:Cn-m formula. The stretched-exponential compact-square
supremum tail is an omitted step supplied by this proof. -/
theorem preliminaryAirySheet_compact_square_norm_tail (R : ℝ) (hR : 0 < R) :
    let W := Icc (-R) R
    let _ : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (Icc (-R) R))
    let e : C(W × W, ℝ × ℝ) :=
      ⟨fun uv => (uv.1.val, uv.2.val),
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)⟩
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
      ∀ t : ℝ, 0 < t →
        μ.real {ω | t < ‖(preliminaryAirySheet
          (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)).comp e‖} ≤
          K * Real.exp (-b * t^((3 : ℝ)/2)) := by
  intro W inst e
  -- Combine the uniform origin and logarithmic-modulus tails.
  obtain ⟨A, a, hA, ha, hlog⟩ := preliminary_sheet_square_log_modulus_tail R hR
  obtain ⟨C₀, C₁, K, c, hC₀, hC₁, hK, hc, hpoint⟩ :=
    preliminary_sheet_compact_point_tail R hR.le
  let d : ℝ := 2 * (C₁ + 5)
  let b : ℝ := min a c / d ^ ((3 : ℝ)/2)
  let cutoff : ℝ := 2 * C₀
  let K' : ℝ := K + A + (Real.exp (-b * cutoff ^ ((3 : ℝ)/2)))⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := div_pos (lt_min ha hc) (Real.rpow_pos_of_pos hd _)
  have hK' : 0 < K' := by dsimp [K']; positivity
  refine ⟨K', b, hK', hb, ?_⟩
  filter_upwards [hlog, hpoint] with n hnlog hnpoint
  intro Ω _ μ _ B hB hind t ht
  let F (ω : Ω) := preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω)
  have hlarge (m : ℝ) (hm : 0 ≤ m) :
      μ.real {ω | C₀ + (C₁+5)*m < ‖(F ω).comp e‖} ≤
        (K+A) * Real.exp (-min a c * m ^ ((3 : ℝ)/2)) := by
    let E : Set Ω := {ω | C₀ + C₁*m < |F ω (0,0)|}
    let L : Set Ω := {ω | ∃ u v : ℝ × ℝ, |u.1| ≤ R ∧ |u.2| ≤ R ∧
      |v.1| ≤ R ∧ |v.2| ≤ R ∧
      m * (Real.sqrt (dist u v / (2*R)) *
      (1 + |Real.log (dist u v / (2*R))|) ^ ((2 : ℝ)/3)) < |F ω u - F ω v|}
    -- Outside the two bad events, bound every value by the origin and its increment.
    have hincl : {ω | C₀ + (C₁+5)*m < ‖(F ω).comp e‖} ⊆ E ∪ L := by
      intro ω hω
      by_contra hbad
      have hE : |F ω (0,0)| ≤ C₀ + C₁*m := le_of_not_gt (fun h => hbad (Or.inl h))
      have hL : ∀ u v : ℝ × ℝ, |u.1| ≤ R → |u.2| ≤ R → |v.1| ≤ R → |v.2| ≤ R →
          |F ω u - F ω v| ≤ m * (Real.sqrt (dist u v / (2*R)) *
          (1 + |Real.log (dist u v / (2*R))|) ^ ((2 : ℝ)/3)) := by
        intro u v hu hv hu' hv'
        exact le_of_not_gt (fun h => hbad (Or.inr ⟨u,v,hu,hv,hu',hv',h⟩))
      have hnorm : ‖(F ω).comp e‖ ≤ C₀ + (C₁+5)*m := by
        apply (ContinuousMap.norm_le ((F ω).comp e) (by positivity)).2
        intro p
        have hp1 : |p.1.val| ≤ R := abs_le.mpr p.1.property
        have hp2 : |p.2.val| ≤ R := abs_le.mpr p.2.property
        have hdist : dist (e p) (0,0) / (2*R) ≤ 1 := by
          apply (div_le_one (by positivity)).2
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          simp only [sub_zero]
          change max |p.1.val| |p.2.val| ≤ 2 * R
          exact max_le (by linarith) (by linarith)
        have hmod := modulus_bound (show 0 ≤ dist (e p) (0,0) / (2*R) by positivity) hdist
        have hdiff := hL (e p) (0,0) hp1 hp2 (by simpa using hR.le) (by simpa using hR.le)
        have htri := abs_sub_le (F ω (e p)) (F ω (0,0)) 0
        simp only [sub_zero, Real.norm_eq_abs, ContinuousMap.comp_apply] at htri ⊢
        nlinarith [mul_le_mul_of_nonneg_left hmod hm]
      exact (not_lt_of_ge hnorm) hω
    -- Apply the union bound and weaken both rates to their minimum.
    have hp := hnpoint 0 0 (by simpa using hR.le) (by simpa using hR.le) μ B hB hind m hm
    have hl := hnlog μ B hB hind m hm
    have hexpa : Real.exp (-a * m ^ ((3 : ℝ)/2)) ≤ Real.exp (-min a c * m ^ ((3 : ℝ)/2)) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ m ^ ((3 : ℝ)/2) := Real.rpow_nonneg hm _
      nlinarith [min_le_left a c]
    have hexpc : Real.exp (-c * m ^ ((3 : ℝ)/2)) ≤ Real.exp (-min a c * m ^ ((3 : ℝ)/2)) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ m ^ ((3 : ℝ)/2) := Real.rpow_nonneg hm _
      nlinarith [min_le_right a c]
    calc
      _ ≤ μ.real (E ∪ L) := measureReal_mono hincl (measure_ne_top μ _)
      _ ≤ μ.real E + μ.real L := measureReal_union_le _ _
      _ ≤ K * Real.exp (-c * m ^ ((3 : ℝ)/2)) + A * Real.exp (-a * m ^ ((3 : ℝ)/2)) := add_le_add hp
        hl
      _ ≤ (K+A) * Real.exp (-min a c * m ^ ((3 : ℝ)/2)) := by nlinarith
  -- Above the cutoff absorb the origin offset into half the threshold.
  by_cases hcut : cutoff ≤ t
  · let m := t / d
    have hm : 0 ≤ m := div_nonneg ht.le hd.le
    have hthreshold : C₀ + (C₁+5)*m ≤ t := by
      dsimp [m, d, cutoff] at *
      have : 0 < 2 * (C₁+5) := by positivity
      field_simp
      nlinarith
    have hrpow : m ^ ((3 : ℝ)/2) = t ^ ((3 : ℝ)/2) / d ^ ((3 : ℝ)/2) := by
      dsimp [m]
      exact Real.div_rpow ht.le hd.le _
    have htail := hlarge m hm
    have hmono : μ.real {ω | t < ‖(F ω).comp e‖} ≤
        μ.real {ω | C₀ + (C₁+5)*m < ‖(F ω).comp e‖} :=
      measureReal_mono (fun _ h => lt_of_le_of_lt hthreshold h) (measure_ne_top μ _)
    rw [hrpow] at htail
    have heq : -min a c * (t ^ ((3 : ℝ)/2) / d ^ ((3 : ℝ)/2)) = -b * t ^ ((3 : ℝ)/2) := by
      dsimp [b]
      ring
    rw [heq] at htail
    have hk : K + A ≤ K' := by
      dsimp [K']
      exact le_add_of_nonneg_right (inv_pos.mpr (Real.exp_pos _)).le
    exact hmono.trans (htail.trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le))
  -- Below the cutoff, the enlarged prefactor dominates total probability.
  · have hpow : t ^ ((3 : ℝ)/2) ≤ cutoff ^ ((3 : ℝ)/2) :=
      Real.rpow_le_rpow ht.le (le_of_not_ge hcut) (by norm_num)
    have hexp : Real.exp (-b * cutoff ^ ((3 : ℝ)/2)) ≤ Real.exp (-b * t ^ ((3 : ℝ)/2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hbase := Real.exp_pos (-b * cutoff ^ ((3 : ℝ)/2))
    have hk : (Real.exp (-b * cutoff ^ ((3 : ℝ)/2)))⁻¹ ≤ K' := by dsimp [K']; linarith [hK, hA]
    calc
      _ ≤ 1 := measureReal_le_one
      _ = (Real.exp (-b * cutoff ^ ((3 : ℝ)/2)))⁻¹ * Real.exp (-b * cutoff ^ ((3 : ℝ)/2)) := by rw
        [inv_mul_cancel₀ hbase.ne']
      _ ≤ K' * Real.exp (-b * t ^ ((3 : ℝ)/2)) := mul_le_mul hk hexp hbase.le hK'.le

end PathLaws.DL
