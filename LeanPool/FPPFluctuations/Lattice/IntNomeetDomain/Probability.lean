/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntNomeetDomain.Geometry
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.PowPinCore.LowerTail
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.StripCompare
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Simultaneous free-time bounds on a finite rectangle of physical endpoints,
and a strip-versus-free upper bound for the rounded central chord. -/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPLattice

theorem int_nomeet_point_sub (N : ℕ) (i j : ℤ) :
    point (vtx N j) - point (vtx 0 i) = pt2 (N : ℝ) ((j : ℝ) - i) := by
  simpa only [Int.cast_natCast, Int.cast_sub, show i + (j - i) = j by omega]
    using pow_point_vtx_sub N (j - i) i

theorem int_nomeet_vertices_ne {N : ℕ} (hN : 0 < N) (i j : ℤ) :
    vtx 0 i ≠ vtx N j := by
  intro he
  have hh : (0 : ℤ) = (N : ℤ) := congrArg Prod.fst he
  exact hN.ne' (by exact_mod_cast hh.symm)

theorem int_nomeet_eventually_exp_le_rpow {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (A d p : ℝ) :
    ∀ᶠ n : ℕ+ in atTop,
      A * ((n : ℕ) : ℝ) ^ d * Real.exp (-(b * ((n : ℕ) : ℝ) ^ η)) ≤
        ((n : ℕ) : ℝ) ^ (-p) := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d + p) / η) b hb).comp
    ((tendsto_rpow_atTop hη).comp int_nomeet_domain_cast_tendsto)).const_mul A
  filter_upwards [(tendsto_order.1 ht).2 1 (by simpa only [mul_zero] using (one_pos : (0 : ℝ) <
    1))] with n hn
  let s : ℝ := (n : ℕ)
  have hs : 0 < s := by change (0 : ℝ) < (n : ℕ); exact_mod_cast n.pos
  change A * ((s ^ η) ^ ((d + p) / η) * Real.exp (-b * s ^ η)) < 1 at hn
  rw [← Real.rpow_mul hs.le, show η * ((d + p) / η) = d + p by field_simp [hη.ne'],
    Real.rpow_add hs, neg_mul] at hn
  rw [Real.rpow_neg hs.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hs p)).mpr
  linarith only [hn]

theorem int_nomeet_eventually_log_le_rpow {L η : ℝ} (hL : 0 < L) (hη : 0 < η) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ n : ℕ+ in atTop, ∀ R : ℝ, 1 ≤ R → R ≤ L * (n : ℕ) →
      Real.log R ^ d ≤ ((n : ℕ) : ℝ) ^ η := by
  let f (n : ℕ+) := L * ((n : ℕ) : ℝ)
  have hf : Tendsto f atTop atTop := int_nomeet_domain_cast_tendsto.const_mul_atTop hL
  have hlim := ((isLittleO_log_rpow_rpow_atTop d hη).comp_tendsto hf).bound
    (inv_pos.mpr (Real.rpow_pos_of_pos hL η))
  filter_upwards [hlim, hf.eventually_ge_atTop 1] with n hn hlarge R hR hRN
  have hs : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
  have hn' : Real.log (f n) ^ d ≤ ((n : ℕ) : ℝ) ^ η := by
    change ‖Real.log (f n) ^ d‖ ≤ (L ^ η)⁻¹ * ‖f n ^ η‖ at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hlarge) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hlarge) _)] at hn
    dsimp only [f] at hn
    rwa [Real.mul_rpow hL.le hs, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hL η).ne'] at hn
  exact (Real.rpow_le_rpow (Real.log_nonneg hR) (Real.log_le_log (zero_lt_one.trans_le hR) hRN)
    hd).trans hn'

theorem int_nomeet_eventually_free_rectangle
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (L η : ℝ) (hL : 0 < L)
    (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (N : ℕ) (D J : Finset ℤ), 0 < N →
      (∀ i ∈ D, ∀ j ∈ J, (N : ℝ) + |(i : ℝ)| + |(j : ℝ)| ≤ L * (n : ℕ)) →
      P {ω | ∃ i ∈ D, ∃ j ∈ J,
        B * ((n : ℕ) : ℝ) ^ (1 / 2 + η) <
          |(passageTime ω (vtx 0 i) (vtx N j) : ℝ) - μ.val (pt2 N ((j : ℝ) - i))|} ≤
        ENNReal.ofReal ((D.card : ℝ) * J.card * Real.exp (-(((n : ℕ) : ℝ) ^ η))) := by
  obtain ⟨A, hA, ht⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨C, hC, hm⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  let B := A * (Real.sqrt L + 1) + C * Real.sqrt L
  have hlog := int_nomeet_eventually_log_le_rpow (L := L + 2) (by linarith) hη (d := 1) zero_le_one
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hlog] with n hn N D J hN hgeom
  let s : ℝ := (n : ℕ)
  let v := s ^ η
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hs' := zero_lt_one.trans_le hs
  have hv : 1 ≤ v := Real.one_le_rpow hs hη.le
  let E (i j : ℤ) := {ω : Config 1 | B * s ^ (1 / 2 + η) <
    |(passageTime ω (vtx 0 i) (vtx N j) : ℝ) - μ.val (pt2 N ((j : ℝ) - i))|}
  have hp (i) (hi : i ∈ D) (j) (hj : j ∈ J) : P (E i j) ≤ ENNReal.ofReal (Real.exp (-v)) := by
    let x := vtx 0 i
    let y := vtx N j
    let R := ‖point y - point x‖
    have hR : R ≤ L * s := by
      change ‖point (vtx N j) - point (vtx 0 i)‖ ≤ _
      rw [int_nomeet_point_sub]
      have h := (pow_norm_pt2_le (N : ℝ) ((j : ℝ) - i)).trans
        (add_le_add_right (abs_sub_le (j : ℝ) 0 (i : ℝ)) _)
      simp only [abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ)), sub_zero, zero_sub, abs_neg] at h
      linarith only [h, hgeom i hi j hj]
    have hlog' : Real.log (2 + R) ≤ v := by
      have hh := hn (2 + R) (by linarith only [norm_nonneg (point y - point x)] : 1 ≤ 2 + R) (by
        change 2 + R ≤ (L + 2) * s
        linarith only [hR, hs])
      simpa only [Real.rpow_one] using hh
    have hroot : Real.sqrt R ≤ Real.sqrt L * s ^ (1 / 2 : ℝ) := by
      simpa only [Real.sqrt_mul hL.le, Real.sqrt_eq_rpow] using Real.sqrt_le_sqrt hR
    have hvsmall : v ≤ s ^ (1 / 2 + η) :=
      Real.rpow_le_rpow_of_exponent_le hs (by linarith)
    have hrootv : Real.sqrt (R * v) ≤ Real.sqrt L * s ^ (1 / 2 + η) := by
      rw [Real.sqrt_mul (norm_nonneg _)]
      have hvroot : Real.sqrt v ≤ v := (Real.sqrt_le_iff).mpr
        ⟨zero_le_one.trans hv, by
          have hnonneg := mul_nonneg (zero_le_one.trans hv) (sub_nonneg.mpr hv)
          nlinarith only [hnonneg]⟩
      refine (mul_le_mul hroot hvroot (Real.sqrt_nonneg _)
        (by positivity)).trans_eq ?_
      change _ * s ^ η = _
      rw [mul_assoc, ← Real.rpow_add hs']
    have herror : A * (Real.sqrt (R * v) + v) + C * Real.sqrt R * Real.log (2 + R) ≤
        B * s ^ (1 / 2 + η) := by
      have h₁ := mul_le_mul_of_nonneg_left (add_le_add hrootv hvsmall) hA.le
      have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hroot hC.le) hlog'
        (Real.log_nonneg (by linarith only [norm_nonneg (point y - point x)] : 1 ≤ 2 + R))
        (by positivity)
      rw [← mul_assoc C, mul_assoc (C * Real.sqrt L)] at h₂
      change _ ≤ (C * Real.sqrt L) * (s ^ (1 / 2 : ℝ) * s ^ η) at h₂
      rw [← Real.rpow_add hs'] at h₂
      dsimp only [B]
      linarith only [h₁, h₂]
    have hxy := int_nomeet_vertices_ne hN i j
    have hmean := hm P hP μ hμ _ _ hxy
    refine (measure_mono ?_).trans (ht P hP _ _ hxy v hv)
    intro ω hw
    change B * s ^ (1 / 2 + η) <
      |(passageTime ω x y : ℝ) - μ.val (pt2 N ((j : ℝ) - i))| at hw
    rw [← int_nomeet_point_sub N i j] at hw
    have ha := abs_sub_le (passageTime ω x y : ℝ)
      (∫ ω', (passageTime ω' x y : ℝ) ∂P) (μ.val (point y - point x))
    rw [abs_of_nonneg (sub_nonneg.mpr hmean.1)] at ha
    change A * (Real.sqrt (R * v) + v) < _
    linarith only [ha, hw, hmean.2, herror]
  calc
    _ ≤ P (⋃ i ∈ D, ⋃ j ∈ J, E i j) := by
      apply measure_mono
      rintro ω ⟨i, hi, j, hj, hw⟩
      exact mem_iUnion₂.mpr ⟨i, hi, mem_iUnion₂.mpr ⟨j, hj, hw⟩⟩
    _ ≤ ∑ i ∈ D, ∑ j ∈ J, P (E i j) :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ =>
        measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i ∈ D, ∑ _j ∈ J, ENNReal.ofReal (Real.exp (-v)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hp i hi j hj
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)), mul_assoc, v, s]

theorem int_nomeet_eventually_strip_rounded
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (h η : ℝ) (hh : 0 < h) (hη : 0 < η) (p : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (t : ℝ), |t| ≤ 1 →
      let N := intNomeetLength n h
      let j : ℤ := round (t * N)
      P {ω | (passageTime ω (vtx 0 0) (vtx N j) : ℝ) + B * ((n : ℕ) : ℝ) ^ η <
        (stripTime 0 N ω (vtx 0 0) (vtx N j)).toReal} ≤
        ENNReal.ofReal (((n : ℕ) : ℝ) ^ (-p)) := by
  obtain ⟨B, hB, htail⟩ :=
    measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
      F hW P hP μ hμ hS (by norm_num) (by norm_num) hC1 2 (by norm_num)
  let r := max p 0 + 1
  obtain ⟨A, hA, hp⟩ := htail r
  have hr : 0 < r := by dsimp [r]; positivity
  have hlog := int_nomeet_eventually_log_le_rpow hh hη hB.le
  let C := A * (h / 2) ^ (-r)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlog, int_nomeet_domain_eventually_length h hh,
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop (4 / h),
    int_nomeet_domain_cast_tendsto.eventually_ge_atTop C] with n hl hn hlarge hC t ht
  let N := intNomeetLength n h
  let j : ℤ := round (t * N)
  let s : ℝ := (n : ℕ)
  have hs : 1 ≤ s := by change (1 : ℝ) ≤ (n : ℕ); exact_mod_cast n.pos
  have hN : 2 ≤ N := by
    have hh' := (div_le_iff₀ hh).mp hlarge
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by linarith only [hn.1, hh']
    exact_mod_cast hN'
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hj : |(j : ℝ) - 0| ≤ 2 * (N : ℝ) := by
    have hrnd : |(j : ℝ) - t * N| ≤ 1 / 2 :=
      (abs_sub_comm _ _).trans_le (abs_sub_round _)
    have hsum : |(j : ℝ)| ≤ |(j : ℝ) - t * N| + |t * N| := by
      simpa only [sub_add_cancel] using abs_add_le ((j : ℝ) - t * N) (t * N)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))] at hsum
    rw [sub_zero]
    linarith only [hsum, hrnd, hN₁, mul_le_of_le_one_left (Nat.cast_nonneg N : 0 ≤ (N : ℝ)) ht]
  have hlog' := hl N hN₁ hn.2
  have hcut : B * Real.log (N : ℝ) ^ B ≤ B * s ^ η := mul_le_mul_of_nonneg_left hlog' hB.le
  have hprob := hp N hN 0 0 j (by simpa only [Int.cast_zero] using hj)
  simp only [zero_add] at hprob
  refine (measure_mono ?_).trans (hprob.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hw
    let T := stripTime 0 N ω (vtx 0 0) (vtx N j)
    let X := passageTime ω (vtx 0 0) (vtx N j)
    change (X : ℝ) + B * s ^ η < T.toReal at hw
    change (X : ℝ≥0∞) + ENNReal.ofReal (B * Real.log (N : ℝ) ^ B) < T
    apply lt_of_not_ge
    intro he
    have hreal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) he
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith only [hreal, hw, hcut]
  · have hs' := zero_lt_one.trans_le hs
    calc
      A * (N : ℝ) ^ (-r) ≤ A * (h / 2 * s) ^ (-r) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hn.1 (neg_nonpos.mpr hr.le)) hA.le
      _ = C * s ^ (-r) := by rw [Real.mul_rpow (by positivity : 0 ≤ h / 2) hs'.le, mul_assoc]
      _ ≤ s * s ^ (-r) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hs'.le _)
      _ = s ^ (1 - r) := by rw [sub_eq_add_neg, Real.rpow_add hs', Real.rpow_one]
      _ ≤ s ^ (-p) := by
        apply Real.rpow_le_rpow_of_exponent_le hs
        dsimp only [r]
        linarith only [le_max_left p 0]

end FPPLattice
