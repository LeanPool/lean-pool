/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.CutBounds
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.FullScale
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Polylog
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Probability
import LeanPool.FPPFluctuations.Curvature.Identity.Ends.Confinement
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Initial polylogarithmic budgets for the free-terminal walk. -/

public section

open Filter

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At admissible lengths, the square-root upper bound on the cost scale is separated
by a power from the layer width in time. -/
theorem whole_small_full_scale (μ : PtNorm 1) {A C G g ε : ℝ} (hC : 0 ≤ C) (hG : 0 < G)
    (hg : 0 < g) (hε : ε < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, 2 ≤ k → ∀ t r : ℝ,
      scaleR μ 1 t ≤ G → 1 ≤ r → r ≤ 4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ) →
      4 * (C * Real.log ((k : ℝ) ^ 20) ^ A) * scaleR μ r t < (1 - ε) * g * (k : ℝ) ^ 19 := by
  let d := (1 - ε) * g
  have hd : 0 < d := mul_pos (sub_pos.mpr hε) hg
  obtain ⟨k₀, hk₀⟩ := whole_eventually_log_le_power (16 * C * G / d) A (1 / 5)
    (by positivity) (by norm_num)
  refine ⟨k₀, fun k hk hk₂ t r hG' hr hr' => ?_⟩
  let n : ℝ := (k : ℝ) ^ 20
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hrn : r ≤ 4 * n ^ (6 / 5 : ℝ) := hr'.trans (by
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by
    norm_num))
  have hsqrt : Real.sqrt r ≤ 2 * n ^ (3 / 5 : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hrn.trans_eq ?_⟩
    rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hn)]
    norm_num
  have hQr : scaleR μ r t ≤ (2 * G) * n ^ (3 / 5 : ℝ) := by
    have hh := scaleR_le_sqrt_mul μ zero_lt_one hr t
    rw [div_one] at hh
    exact hh.trans ((mul_le_mul hsqrt hG' (FPPLattice.Provider.scaleR_spec μ zero_lt_one t).1.le
      (by positivity)).trans_eq (by ring))
  have hcoef : 16 * C * G * Real.log n ^ A ≤ n ^ (1 / 5 : ℝ) * d := by
    have hh := hk₀ k hk
    change 16 * C * G / d * Real.log n ^ A ≤ _ at hh
    rwa [div_mul_eq_mul_div, div_le_iff₀ hd] at hh
  have hprod := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (zero_le_one.trans hn) (3 / 5))
  have hL : n ^ (19 / 20 : ℝ) = (k : ℝ) ^ 19 := by
    dsimp [n]
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (k : ℝ))]
    norm_num
  calc
    _ ≤ 4 * (C * Real.log n ^ A) * ((2 * G) * n ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hQr (mul_nonneg (by norm_num) (mul_nonneg hC (Real.rpow_nonneg
      (Real.log_nonneg hn) A)))
    _ = (16 * C * G * Real.log n ^ A * n ^ (3 / 5 : ℝ)) / 2 := by ring
    _ ≤ (n ^ (1 / 5 : ℝ) * d * n ^ (3 / 5 : ℝ)) / 2 :=
      div_le_div_of_nonneg_right hprod (by norm_num)
    _ = (d * n ^ (4 / 5 : ℝ)) / 2 := by
      rw [mul_comm (n ^ (1 / 5 : ℝ)) d, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hn)]
      norm_num
    _ < d * n ^ (19 / 20 : ℝ) := by
      have hh := Real.rpow_le_rpow_of_exponent_le hn (show (4 / 5 : ℝ) ≤ 19 / 20 by norm_num)
      have hp : 0 < d * n ^ (4 / 5 : ℝ) := by positivity
      exact (half_lt_self hp).trans_le (mul_le_mul_of_nonneg_left hh hd.le)
    _ = _ := by rw [hL]

/-- Polylogarithmic bounds at full scale, uniform errors at every shorter scale, and
the separation needed for the angular estimate. -/
theorem whole_initial_budgets (μ : PtNorm 1) {A Z T c u ε p K G g : ℝ}
    (hA : 0 < A) (hZ : 0 < Z) (hT : 0 < T) (hc : 0 < c) (hu : 0 < u)
    (hε₀ : 0 < ε) (hε : ε < 1) (hp : 0 ≤ p) (hK : 0 < K) (hG : 0 < G) (hg : 0 < g)
    (hG' : ∀ t : ℝ, |t| ≤ 5 / 4 → scaleR μ 1 t ≤ G)
    (hprofile : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ l : ℝ, 1 ≤ l → ∀ w : ℝ,
      profileK μ t l w ≤ K * (1 + |w| / scaleW μ l t) ^ p * scaleR μ l t) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∃ k₀ : ℕ,
    ∀ k ≥ k₀, 2 ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ a b : ℤ, a < b →
    let L := k ^ 19
    let n : ℝ := (k : ℝ) ^ 20
    let r : ℝ := (b - a) * L
    let J := C * Real.log n ^ D
    r ≤ 4 * n ^ (101 / 100 : ℝ) →
    ∀ (x y : ℤ) (ω : Config 1)
      (π : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b y)), IsLayeredWalk L a b π →
      ∀ s₀ : ℝ, (L : ℝ) ≤ s₀ → s₀ ≤ r →
      let h : ℝ := x - t * (a * L)
      let S : ℝ := Real.log n ^ A * scaleR μ s₀ t
      IntervalTests μ t h L a b c u ε T (Real.log n ^ Z) ω →
      (∀ (w : ℤ) (q : (latticeGraph 1).Walk (cutSite L a x) (cutSite L b w)),
        IsLayeredWalk L a b q → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω q + S) →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ J * scaleR μ r t ∧
      (∀ v ∈ π.support, |lineOffset t h v| ≤ J * scaleW μ r t) ∧
      (∀ l : ℝ, (L : ℝ) ≤ l → ∀ v ∈ π.support, ∀ w ∈ π.support,
        testError μ t h T (Real.log n ^ Z) r l v w ≤ J * scaleR μ l t) ∧
      0 ≤ S ∧ Real.log n ^ A ≤ J ∧
      4 * J * scaleR μ r t < (1 - ε) * g * L := by
  obtain ⟨q, hq, hqLo⟩ := ends_exists_scaleR_lower μ
  obtain ⟨K₀, hK₀, herror⟩ := whole_full_error_bound hT
  let M := q⁻¹ ^ 2
  let d := K₀ * (2 + Real.log 3) ^ T
  let e := T * (6 + Real.log 6 + Real.log 10) ^ T
  let P := max A (max Z 1 * T)
  let B := (1 + ε) * K * (1 + M) ^ p + d * (1 + M) ^ (1 / 2 : ℝ) + 1
  let H := 1 + 2 * (B + B / c) + (2 * d / c) ^ 2
  let C := 1 + B + H + e
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hP : 0 < P := hA.trans_le (le_max_left ..)
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨k₁, hk₁⟩ := whole_eventually_log_le_power H (2 * P) 1 hH.le one_pos
  obtain ⟨k₂, hk₂⟩ := whole_small_full_scale μ (A := 2 * P) hC.le hG hg hε
  refine ⟨C, 2 * P, hC, by positivity, max (max k₁ k₂) ⌈1 / (2 * u)⌉₊, ?_⟩
  intro k hk hk₂' t ht a b hab
  dsimp only
  intro hr x y ω π hπ s₀ hs₀ hs₀' htest hslack
  let L : ℕ := k ^ 19
  let n : ℝ := (k : ℝ) ^ 20
  let r : ℝ := ((b : ℝ) - a) * L
  let f := Real.log n ^ P
  let z := Real.log n ^ Z
  let h := (x : ℝ) - t * (a * L)
  let S := Real.log n ^ A * scaleR μ s₀ t
  let Q := scaleR μ r t
  let W := scaleW μ r t
  let J := C * Real.log n ^ (2 * P)
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hf₀ : 1 ≤ Real.log n := ends_one_le_log hk₂'
  have hf : 1 ≤ f := Real.one_le_rpow hf₀ hP.le
  have hz : 1 ≤ z := Real.one_le_rpow hf₀ hZ.le
  have hL : 2 ≤ L := (by decide : 2 ≤ 2 ^ 19).trans (Nat.pow_le_pow_left hk₂' 19)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL₀ := zero_lt_one.trans_le hL₁
  have hr₁ : 1 ≤ r := hL₁.trans (hs₀.trans hs₀')
  have hr₀ := zero_lt_one.trans_le hr₁
  have hs₀₀ := hL₀.trans_le hs₀
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hr₀ t).1
  have hW : 0 < W := sq_pos_of_pos hQ
  have hSmul : S ≤ f * Q := by
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hf₀ (le_max_left ..))
      (scaleR_mono μ hs₀₀ hs₀' t) (FPPLattice.Provider.scaleR_spec μ hs₀₀ t).1.le (by positivity)
  have hbudgetErr : K₀ * (1 + z + Real.log 3) ^ T ≤ d * f := by
    have hb : 1 + z + Real.log 3 ≤ (2 + Real.log 3) * z := by
      nlinarith only [hz, mul_nonneg hlog3 (sub_nonneg.mpr hz)]
    have hh := Real.rpow_le_rpow (by positivity) hb hT.le
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans hz)] at hh
    apply (mul_le_mul_of_nonneg_left hh hK₀.le).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    dsimp [z, f]
    rw [← Real.rpow_mul (zero_le_one.trans hf₀)]
    exact Real.rpow_le_rpow_of_exponent_le hf₀
      ((mul_le_mul_of_nonneg_right (le_max_left Z 1) hT.le).trans (le_max_right ..))
  have hceil : 1 / (2 * u) ≤ (L : ℝ) := by
    have hh : ⌈1 / (2 * u)⌉₊ ≤ k := (le_max_right ..).trans hk
    have hkL : (k : ℝ) ≤ L := by
      change (k : ℝ) ≤ ((k ^ 19 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      calc
        (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 19 := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by decide)
    exact (Nat.le_ceil _).trans ((show (⌈1 / (2 * u)⌉₊ : ℝ) ≤ (k : ℝ) by exact_mod_cast hh).trans
    hkL)
  have hu' : 1 / 2 ≤ u * r := by
    have h := (div_le_iff₀ (show 0 < 2 * u by positivity)).mp hceil
    linarith only [h, mul_le_mul_of_nonneg_left (hs₀.trans hs₀') hu.le]
  have hstart : lineOffset t h (cutSite L a x) = 0 := by
    simp only [lineOffset, cutSite, vtx, h, Int.cast_mul, Int.cast_natCast]
    ring
  have hcentral : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * f * Q := by
    refine (whole_central_competitor hL hab hu' htest hslack (Q := (B - 1) * f * Q) ?_).trans ?_
    · intro w hw
      have hqW : q ^ 2 ≤ W := pow_le_pow_left₀ hq.le (hqLo r t hr₀) 2
      have hnorm : |lineOffset t 0 (cutSite L b w - cutSite L a x)| / W ≤ M := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_pos_of_pos hq) hqW
        apply (div_le_div_of_nonneg_right hw hW.le).trans (h.trans ?_)
        dsimp [M]
        rw [inv_pow]
        rw [← one_div (q ^ 2)]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      have hx : |lineOffset t h (cutSite L a x) / W| ≤ M := by
        rw [hstart, zero_div, abs_zero]; exact sq_nonneg _
      have hw' : |lineOffset t h (cutSite L b w) / W| ≤ M := by
        rw [abs_div, abs_of_pos hW, ← sub_zero (lineOffset t h (cutSite L b w)), ← hstart,
          lineOffset_sub]
        exact hnorm
      let d' := lineOffset t 0 (cutSite L b w - cutSite L a x)
      have hprof : profileK μ t r d' ≤ K * (1 + M) ^ p * Q := by
        apply (hprofile t ht r hr₁ d').trans
        gcongr
      have herr := (herror μ t h r z _ _ M hr₀ (zero_le_one.trans hz) (sq_nonneg _) hx hw').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudgetErr (by positivity)) hQ.le)
      have h := add_le_add (mul_le_mul_of_nonneg_left hprof (by positivity : 0 ≤ 1 + ε)) herr
      apply h.trans
      dsimp only [B]
      nlinarith only [mul_nonneg (show 0 ≤ (1 + ε) * K * (1 + M) ^ p * Q by positivity)
        (sub_nonneg.mpr hf)]
    · linarith only [hSmul, show (B - 1) * f * Q = B * f * Q - f * Q by ring]
  have hnorm := whole_full_visits (by omega : 1 ≤ L) hab hc (show 0 ≤ B * f by positivity) htest
    (D := d * f) (fun v w M hM hv hw =>
      (herror μ t h r z v w M hr₀ (zero_le_one.trans hz) hM hv hw).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudgetErr (by positivity)) hQ.le))
    π hπ rfl hcentral
  have hHf : 1 + 2 * (B * f + B * f / c) + (2 * (d * f) / c) ^ 2 ≤ H * f ^ 2 := by
    have hf' : f ≤ f ^ 2 := le_self_pow₀ hf (by decide)
    dsimp only [H]
    have h := mul_le_mul_of_nonneg_left hf' (show 0 ≤ 2 * (B + B / c) by positivity)
    calc
      _ = 1 + 2 * (B + B / c) * f + (2 * d / c) ^ 2 * f ^ 2 := by ring
      _ ≤ f ^ 2 + 2 * (B + B / c) * f ^ 2 + (2 * d / c) ^ 2 * f ^ 2 :=
        add_le_add_left (add_le_add (one_le_pow₀ hf) h) _
      _ = _ := by ring
  have hfD : f ^ 2 = Real.log n ^ (2 * P) := by
    dsimp [f]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hf₀)]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm]
  have hnHeight : H * f ^ 2 ≤ n := by
    rw [hfD]
    simpa only [Real.rpow_one] using hk₁ k ((le_max_left ..).trans ((le_max_left ..).trans hk))
  have hJ (d : ℝ) (hd : d ≤ C) : d * f ^ 2 ≤ J := by
    rw [hfD]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  have hf' : f ≤ f ^ 2 := le_self_pow₀ hf (by decide)
  have hBf : B * f ≤ J := (mul_le_mul_of_nonneg_left hf' hB.le).trans
    (hJ B (by dsimp [C]; linarith only [hH, he]))
  have hHfJ : H * f ^ 2 ≤ J := hJ H (by dsimp [C]; linarith only [hB, he])
  have hheight : ∀ v ∈ π.support, |lineOffset t h v| ≤ H * f ^ 2 * W := by
    intro v hv
    have hh := (hnorm v hv).trans hHf
    rw [abs_div, abs_of_pos hW] at hh
    exact (div_le_iff₀ hW).mp hh
  have hS : 0 ≤ S := mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) A)
    (FPPLattice.Provider.scaleR_spec μ hs₀₀ t).1.le
  refine ⟨hcentral.trans (mul_le_mul_of_nonneg_right hBf hQ.le), ?_, ?_, hS, ?_, ?_⟩
  · intro v hv
    exact (hheight v hv).trans (mul_le_mul_of_nonneg_right hHfJ hW.le)
  · intro l hl v hv w hw
    have hrn : r ≤ 4 * n ^ 2 := hr.trans (by
      gcongr
      rw [← Real.rpow_natCast n 2]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    have hrl : r / l ≤ 4 * n ^ 2 := (div_le_iff₀ (hL₀.trans_le hl)).mpr
      (hrn.trans (le_mul_of_one_le_right (by positivity) (hL₁.trans hl)))
    have hh := whole_error_at_scale μ t h (B := Z) hT hf₀ hn (hL₀.trans_le hl) hr₀ hrl
      ((hheight v hv).trans (mul_le_mul_of_nonneg_right hnHeight hW.le))
      ((hheight w hw).trans (mul_le_mul_of_nonneg_right hnHeight hW.le))
    apply hh.trans
    have hEf : Real.log n ^ (max Z 1 * T) ≤ f :=
      Real.rpow_le_rpow_of_exponent_le hf₀ (le_max_right ..)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hEf.trans hf') he.le).trans
      (hJ e (by dsimp [C]; linarith only [hB, hH])))
      (FPPLattice.Provider.scaleR_spec μ (hL₀.trans_le hl) t).1.le
  · exact (Real.rpow_le_rpow_of_exponent_le hf₀ (le_max_left A _)).trans (hf'.trans
      (by simpa only [one_mul] using hJ 1 (by dsimp [C]; linarith only [hB, hH, he])))
  · simpa only [Nat.cast_pow, L, r] using
      hk₂ k ((le_max_right ..).trans ((le_max_left ..).trans hk)) hk₂' t r (hG' t ht) hr₁ hr

end FPPCurvature
