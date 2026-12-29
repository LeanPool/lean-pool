/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianIncrementComparison
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianStationaryIncrementGaussian
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianIncrementDrift
import Mathlib.Tactic

/-! Brownian bulk increment tails from the finite rectangle
`eq:BDPstatcoupling`, Brownian tail route Step 5. The increment order follows
the approved correction to DOV `P:dyson-tails`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

private theorem measurable_bulk_at_zero (n : ℕ+) (t : ℝ≥0) :
    Measurable (shortExitBulkValue n 0 t zero_le) := by
  have hc : Continuous (fun g => rateOneVerticalProfiles n g
      ⟨n.val - 1, by have := n.pos; omega⟩) := by
    apply continuous_pi
    intro i
    exact (ContinuousMap.continuous_precomp
      ⟨Real.toNNReal, continuous_real_toNNReal⟩).comp (continuous_apply _)
  change Measurable (fun g => shortExitBulkValue n 0 t zero_le g)
  simp only [shortExitBulkValue_zero]
  exact (measurable_lastPassage_profiles (horizontalInterval t t.val_nonneg)).comp hc.measurable

/-- The later bulk value minus the earlier one, centered at any real value,
has the two wrong-exit bounds and a Gaussian remainder. This is Brownian
tail route Step 5 on `eq:BDPstatcoupling`, with the corrected increment order
in DOV `P:dyson-tails`. The cutoff includes equality. -/
theorem brownian_bulk_increment_tail
    (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (s T : ℝ≥0) (hs : 0 < s) (hsT : s < T)
    (δ : ℝ) (hδ : 0 < δ)
    (hδT : δ ≤ Real.sqrt ((n.val : ℝ) / (T : ℝ)) / 2)
    (d x : ℝ) (hx : 0 ≤ x) :
    let N := (n.val : ℝ)
    let ν := rectangleBrownianInputLaw n P
    let h := T - s
    let α := Real.sqrt (N / (s : ℝ))
    let β := Real.sqrt (N / (T : ℝ))
    let B := max ((α + δ) * (h : ℝ) - d) (d - (β - δ) * (h : ℝ))
    ν.real {g | x + B ≤ |shortExitBulkValue n 0 T zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} ≤
      Real.exp (-(s : ℝ) * δ ^ 3 / (128 * α)) +
        Real.exp (-(T : ℝ) * δ ^ 3 / (128 * β)) +
        2 * Real.exp (-(x ^ 2) / (2 * (h : ℝ))) := by
  intro N ν h α β B
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast n.pos
  have hsR : 0 < (s : ℝ) := hs
  have hTR : 0 < (T : ℝ) := hs.trans hsT
  -- Check truncated subtraction before using the real duration.
  have hhcoe : (h : ℝ) = (T : ℝ) - (s : ℝ) := NNReal.coe_sub hsT.le
  have hh : 0 < (h : ℝ) := by rw [hhcoe]; exact sub_pos.mpr hsT
  have hβα : β ≤ α := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left hN.le hsR hsT.le)
  have hδs : δ ≤ α / 2 := hδT.trans (div_le_div_of_nonneg_right hβα (by norm_num))
  let rPlus := α + δ
  let rMinus := β - δ
  have hrPlus : 0 < rPlus := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ
  have hrMinus : 0 < rMinus := by dsimp only [rMinus]; linarith only [hδ, hδT]
  let E := Measure.pi (fun _ : Fin n.val => expMeasure 1)
  let μ := E.prod ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  have : IsProbabilityMeasure E := by dsimp only [E]; infer_instance
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let ΔL := fun eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ)) =>
    shortExitBulkValue n 0 T zero_le eg.2 - shortExitBulkValue n 0 s zero_le eg.2
  let ΔF := fun (r : ℝ) (hr : 0 < r)
      (eg : (Fin n.val → ℝ) × (Fin (n.val + 1) → C(ℝ≥0, ℝ))) =>
    coupledRectangleValue n r r hr T eg - coupledRectangleValue n r r hr s eg
  let F := {eg | ΔF rPlus hrPlus eg < ΔL eg ∨ ΔL eg < ΔF rMinus hrMinus eg}
  let G := {eg | x ≤ ΔF rPlus hrPlus eg - rPlus * (h : ℝ) ∨
    ΔF rMinus hrMinus eg - rMinus * (h : ℝ) ≤ -x}
  -- Both accepted estimates use exactly this exponential and Brownian input.
  have hfail : μ.real F ≤ Real.exp (-(s : ℝ) * δ ^ 3 / (128 * α)) +
      Real.exp (-(T : ℝ) * δ ^ 3 / (128 * β)) :=
    brownian_concrete_increment_comparison_probability n P hB hind s T hs hsT.le
      δ hδ hδs hδT
  have hgauss : μ.real G ≤ 2 * Real.exp (-(x ^ 2) / (2 * (h : ℝ))) :=
    coupledRectangleValue_centered_increment_tails_le n P hB hind
      rPlus rMinus hrPlus hrMinus s T hsT x hx
  -- Outside failure, each absolute-value branch forces the corresponding tail.
  have hsub : {eg | x + B ≤ |ΔL eg - d|} ⊆ F ∪ G := by
    intro eg heg
    change x + B ≤ |ΔL eg - d| at heg
    by_cases hf : eg ∈ F
    · exact Or.inl hf
    · right
      have hbounds : ΔL eg ≤ ΔF rPlus hrPlus eg ∧ ΔF rMinus hrMinus eg ≤ ΔL eg := by
        exact ⟨le_of_not_gt (fun h => hf (Or.inl h)),
          le_of_not_gt (fun h => hf (Or.inr h))⟩
      have hBplus : rPlus * (h : ℝ) - d ≤ B := le_max_left _ _
      have hBminus : d - rMinus * (h : ℝ) ≤ B := le_max_right _ _
      rcases (le_abs.mp heg) with hu | hl
      · left
        linarith only [hu, hBplus, hbounds.1]
      · right
        linarith only [hl, hBminus, hbounds.2]
  -- Measurability at both endpoints permits projection to the Brownian input law.
  have hmeas : MeasurableSet {g | x + B ≤ |shortExitBulkValue n 0 T zero_le g -
      shortExitBulkValue n 0 s zero_le g - d|} := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using measurableSet_le measurable_const
      (((measurable_bulk_at_zero n T).sub (measurable_bulk_at_zero n s)).sub_const d).norm
  have hproj : μ.real {eg | x + B ≤ |ΔL eg - d|} =
      ν.real {g | x + B ≤ |shortExitBulkValue n 0 T zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} := by
    unfold Measure.real
    rw [← (measurePreserving_snd (μ := E) (ν := ν)).map_eq,
      Measure.map_apply measurable_snd hmeas]
    rfl
  calc
    _ = μ.real {eg | x + B ≤ |ΔL eg - d|} := hproj.symm
    _ ≤ μ.real (F ∪ G) := measureReal_mono hsub
    _ ≤ μ.real F + μ.real G := measureReal_union_le F G
    _ ≤ _ := add_le_add hfail hgauss

private theorem moderate_increment_scale {N A C k m H : ℝ}
    (hN : 1 ≤ N) (hA : 0 < A) (hC : 0 < C) (hk : 0 < k)
    (hkA : k * Real.sqrt A ≤ 1 / 4) (hH : 0 < H)
    (hscale : H ≤ A * N ^ ((2 : ℝ) / 3)) (hm : 1 ≤ m)
    (hlarge : 4 * A ^ ((3 : ℝ) / 2) ≤ m) (hmC : m ≤ C * Real.sqrt N) :
    let δ := k * m ^ ((2 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3)
    0 < δ ∧ δ ≤ k * C ^ ((2 : ℝ) / 3) ∧
      N * δ ^ 3 = k ^ 3 * m ^ 2 ∧ Real.sqrt H * (δ + H / N) ≤ m / 2 := by
  intro δ
  have hN0 : 0 < N := by linarith only [hN]
  have hm0 : 0 < m := by linarith only [hm]
  let c := N ^ ((1 : ℝ) / 3)
  let q := m ^ ((2 : ℝ) / 3)
  let a := Real.sqrt A
  have hc : 0 < c := Real.rpow_pos_of_pos hN0 _
  have hq : 0 < q := Real.rpow_pos_of_pos hm0 _
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  -- Use positive cube roots to keep all fractional-power identities explicit.
  have hc3 : c ^ 3 = N := by
    dsimp only [c]
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have hc2 : N ^ ((2 : ℝ) / 3) = c ^ 2 := by
    dsimp only [c]
    rw [← Real.rpow_mul_natCast hN0.le]
    norm_num
  have hq3 : q ^ 3 = m ^ 2 := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hm0.le]
    norm_num
  have hcn : N ^ (-(1 : ℝ) / 3) = c⁻¹ := by
    convert Real.rpow_neg hN0.le ((1 : ℝ) / 3) using 1
    norm_num [c]
  have hδeq : δ = k * q / c := by dsimp only [δ, q]; rw [hcn]; rfl
  have hδ : 0 < δ := by rw [hδeq]; positivity
  have hqbound : q ≤ C ^ ((2 : ℝ) / 3) * c := by
    calc
      q ≤ (C * Real.sqrt N) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hm0.le hmC (by norm_num)
      _ = C ^ ((2 : ℝ) / 3) * c := by
        rw [Real.mul_rpow hC.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hN0.le]
        norm_num [c]
  have hδbound : δ ≤ k * C ^ ((2 : ℝ) / 3) := by
    rw [hδeq]
    apply (div_le_iff₀ hc).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hqbound hk.le]
  have hcubic : N * δ ^ 3 = k ^ 3 * m ^ 2 := by
    rw [hδeq, div_pow, mul_pow, ← hc3, ← hq3]
    field_simp
  -- The duration scale bounds both sqrt H and H/N, as in BrownianIncrementDrift.
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  have ha3 : a ^ 3 = A ^ ((3 : ℝ) / 2) := by
    dsimp only [a]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hA.le]
    norm_num
  rw [hc2] at hscale
  have hroot : Real.sqrt H ≤ a * c := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [hscale, ha2, sq_nonneg c]⟩
  have hdiv : H / N ≤ A / c := by
    apply (div_le_div_iff₀ hN0 hc).mpr
    rw [← hc3]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hc.le]
  have hdrift : Real.sqrt H * (δ + H / N) ≤ a ^ 3 + k * a * q := by
    calc
      _ ≤ (a * c) * (δ + A / c) :=
        mul_le_mul hroot (by linarith only [hdiv]) (by positivity) (by positivity)
      _ = a ^ 3 + k * a * q := by
        rw [hδeq, ← ha2]
        field_simp
        ring
  have hqm : q ≤ m := Real.rpow_le_self_of_one_le hm (by norm_num)
  have hsmall : a ^ 3 + k * a * q ≤ m / 2 := by
    rw [ha3]
    have hprod := mul_le_mul_of_nonneg_right hkA hq.le
    change k * a * q ≤ (1 / 4 : ℝ) * q at hprod
    linarith only [hlarge, hprod, hqm]
  exact ⟨hδ, hδbound, hcubic, hdrift.trans hsmall⟩

/-- At time n, moderate Brownian bulk increments have a Gaussian tail for
every center between the characteristic drift and the tangent drift.
This is Brownian tail route Step 5 on `eq:BDPstatcoupling`, with the
corrected order of DOV `P:dyson-tails`. Both range endpoints and the tail
cutoff include equality. -/
theorem brownian_bulk_increment_moderate_tail
    (n : ℕ+) (P : Measure (StationaryOCY.LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, PathLaws.IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : StationaryOCY.LastPassageModel n.val => M.val i) P)
    (A C k m : ℝ) (h : ℝ≥0) (d : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hk : 0 < k) (hk1 : k ≤ 1)
    (hkA : k * Real.sqrt A ≤ 1 / 4)
    (hkC : k * C ^ ((2 : ℝ) / 3) ≤ 1 / (2 * Real.sqrt (1 + A)))
    (hh : 0 < h) (hscale : (h : ℝ) ≤ A * (n.val : ℝ) ^ ((2 : ℝ) / 3))
    (hm : 1 ≤ m) (hlarge : 4 * A ^ ((3 : ℝ) / 2) ≤ m)
    (hmC : m ≤ C * Real.sqrt (n.val : ℝ))
    (hdlo : Real.sqrt ((n.val : ℝ) / ((n.val : ℝ) + (h : ℝ))) * (h : ℝ) ≤ d)
    (hdhi : d ≤ (h : ℝ)) :
    let ν := rectangleBrownianInputLaw n P
    let s := (n.val : ℝ≥0)
    let T := s + h
    ν.real {g | m * Real.sqrt (h : ℝ) ≤ |shortExitBulkValue n 0 T zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} ≤
      4 * Real.exp (-(k ^ 3 * m ^ 2) / 128) := by
  intro ν s T
  let N := (n.val : ℝ)
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast n.pos
  have hN0 : 0 < N := by linarith only [hN]
  have hhR : 0 < (h : ℝ) := hh
  have hs : 0 < s := by dsimp only [s]; exact_mod_cast n.pos
  have hsT : s < T := lt_add_of_pos_right s hh
  -- Subtract in NNReal first; the real duration is then exactly h.
  have hduration : T - s = h := add_tsub_cancel_left s h
  have hTcoe : (T : ℝ) = N + (h : ℝ) := rfl
  let β := Real.sqrt (N / (N + (h : ℝ)))
  let δ := k * m ^ ((2 : ℝ) / 3) * N ^ (-(1 : ℝ) / 3)
  let x := m * Real.sqrt (h : ℝ) / 2
  have hα : Real.sqrt ((n.val : ℝ) / (s : ℝ)) = 1 := by
    change Real.sqrt (N / N) = 1
    rw [div_self hN0.ne', Real.sqrt_one]
  have hβ : 0 < β := Real.sqrt_pos.mpr (div_pos hN0 (by positivity))
  obtain ⟨_, hslopelo, hslopehi, hgap⟩ :=
    LastPassage.brownian_increment_shape_slope hN0 hhR
  have hβone : β ≤ 1 := hslopelo.trans hslopehi
  obtain ⟨hδ, hδC, hcubic, hdrift⟩ :=
    moderate_increment_scale hN hA hC hk hkA hhR hscale hm hlarge hmC
  change 0 < δ at hδ
  change δ ≤ k * C ^ ((2 : ℝ) / 3) at hδC
  change N * δ ^ 3 = k ^ 3 * m ^ 2 at hcubic
  change Real.sqrt (h : ℝ) * (δ + (h : ℝ) / N) ≤ m / 2 at hdrift
  -- N >= 1 gives N+h <= (1+A)N and hence the lower characteristic bound.
  have hNpow : N ^ ((2 : ℝ) / 3) ≤ N :=
    Real.rpow_le_self_of_one_le hN (by norm_num)
  have hNH : N + (h : ℝ) ≤ (1 + A) * N := by
    have hb := mul_le_mul_of_nonneg_left hNpow hA.le
    nlinarith only [hscale, hb]
  have hratio : 1 / (1 + A) ≤ N / (N + (h : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [hNH]
  have hβlower : 1 / Real.sqrt (1 + A) ≤ β := by
    have hb := Real.sqrt_le_sqrt hratio
    rwa [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hb
  have hδβ : δ ≤ β / 2 := by
    have hb := div_le_div_of_nonneg_right hβlower (by norm_num : (0 : ℝ) ≤ 2)
    have he : 1 / (2 * Real.sqrt (1 + A)) = (1 / Real.sqrt (1 + A)) / 2 := by ring
    rw [← he] at hb
    exact hδC.trans (hkC.trans hb)
  -- The whole center interval has the same drift excess bound, including d=h.
  let B := max ((1 + δ) * (h : ℝ) - d) (d - (β - δ) * (h : ℝ))
  have hgapH : (1 - β) * (h : ℝ) ≤ (h : ℝ) / N * (h : ℝ) :=
    mul_le_mul_of_nonneg_right hgap hhR.le
  have hcommon : (δ + (h : ℝ) / N) * (h : ℝ) ≤ x := by
    have hb := mul_le_mul_of_nonneg_right hdrift (Real.sqrt_nonneg (h : ℝ))
    have hsqrt : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt h.val_nonneg
    calc
      _ = Real.sqrt (h : ℝ) * (δ + (h : ℝ) / N) * Real.sqrt (h : ℝ) := by
        calc
          _ = Real.sqrt (h : ℝ) ^ 2 * (δ + (h : ℝ) / N) := by rw [hsqrt]; ring
          _ = _ := by ring
      _ ≤ m / 2 * Real.sqrt (h : ℝ) := hb
      _ = x := by dsimp only [x]; ring
  have hBdrift : B ≤ x := by
    apply max_le
    · have hb : (1 + δ) * (h : ℝ) - d ≤ (δ + (h : ℝ) / N) * (h : ℝ) := by
        change β * (h : ℝ) ≤ d at hdlo
        nlinarith only [hdlo, hgapH]
      exact hb.trans hcommon
    · have hb : d - (β - δ) * (h : ℝ) ≤ (δ + (h : ℝ) / N) * (h : ℝ) := by
        nlinarith only [hdhi, hgapH]
      exact hb.trans hcommon
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hcutoff : x + B ≤ m * Real.sqrt (h : ℝ) := by
    dsimp only [x] at hBdrift ⊢
    linarith only [hBdrift]
  -- Apply the arbitrary-endpoint theorem and retain the weak cutoff by inclusion.
  have htail := brownian_bulk_increment_tail n P hB hind s T hs hsT δ hδ
    (by simpa only [hTcoe] using hδβ) d x hx
  dsimp only at htail
  rw [hduration, hα, hTcoe] at htail
  change ν.real {g | x + B ≤ |shortExitBulkValue n 0 T zero_le g -
      shortExitBulkValue n 0 s zero_le g - d|} ≤
    Real.exp (-N * δ ^ 3 / (128 * 1)) +
      Real.exp (-(N + (h : ℝ)) * δ ^ 3 / (128 * β)) +
      2 * Real.exp (-(x ^ 2) / (2 * (h : ℝ))) at htail
  have : IsProbabilityMeasure ν := isProbabilityMeasure_rectangleBrownianInputLaw n P hB hind
  have hmono : ν.real {g | m * Real.sqrt (h : ℝ) ≤
      |shortExitBulkValue n 0 T zero_le g - shortExitBulkValue n 0 s zero_le g - d|} ≤
      ν.real {g | x + B ≤ |shortExitBulkValue n 0 T zero_le g -
        shortExitBulkValue n 0 s zero_le g - d|} :=
    measureReal_mono (fun _ hg => hcutoff.trans hg)
  -- Both wrong-exit exponents dominate k^3 m^2 / 128.
  have heplus : -N * δ ^ 3 / (128 * 1) = -(k ^ 3 * m ^ 2) / 128 := by
    rw [← hcubic]
    ring
  have hden : 0 < 128 * β := by positivity
  have hcoeff : N * β ≤ N + (h : ℝ) := by nlinarith only [hβone, hN0, hhR]
  have hprod := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hδ.le 3)
  have heminus : -(N + (h : ℝ)) * δ ^ 3 / (128 * β) ≤ -(k ^ 3 * m ^ 2) / 128 := by
    have hb : k ^ 3 * m ^ 2 / 128 ≤ (N + (h : ℝ)) * δ ^ 3 / (128 * β) := by
      rw [← hcubic]
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 128) hden).mpr
      nlinarith only [hprod]
    simpa only [neg_div, neg_mul] using neg_le_neg hb
  -- The Gaussian exponent is exactly -m^2/8, stronger since 0<k<=1.
  have hegauss : -(x ^ 2) / (2 * (h : ℝ)) = -(m ^ 2) / 8 := by
    dsimp only [x]
    have hsqrt : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt h.val_nonneg
    rw [div_pow, mul_pow, hsqrt]
    field_simp
    ring
  have hk3 : k ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hk.le hk1 3
  have hecompare : -(m ^ 2) / 8 ≤ -(k ^ 3 * m ^ 2) / 128 := by
    have hb := mul_le_mul_of_nonneg_right hk3 (sq_nonneg m)
    nlinarith only [hb, sq_nonneg m]
  calc
    _ ≤ _ := hmono.trans htail
    _ ≤ Real.exp (-(k ^ 3 * m ^ 2) / 128) + Real.exp (-(k ^ 3 * m ^ 2) / 128) +
        2 * Real.exp (-(k ^ 3 * m ^ 2) / 128) := by
      rw [heplus, hegauss]
      exact add_le_add (add_le_add le_rfl (Real.exp_le_exp.mpr heminus))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hecompare) (by norm_num))
    _ = _ := by ring

end PathLaws.DL

end
