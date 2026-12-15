/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Sum
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith

/-! The free kernel lower tail for chords at a fixed angle away from the reference ray. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem sc_tight_far_concentration_scale {C α J : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hJ : 1 ≤ J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R r : ℝ}, 0 ≤ R → 0 ≤ r → r ≤ J * R →
      C * (Real.sqrt (r * (δ * R)) + δ * R) ≤ α * R := by
  let d := min 1 (α / (C * (J + 1)))
  have hd : 0 < d := lt_min one_pos (div_pos hα (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdα : C * (J + 1) * d ≤ α := by
    have hh := (le_div_iff₀ (show 0 < C * (J + 1) by positivity)).mp
      (min_le_right 1 (α / (C * (J + 1))))
    change d * (C * (J + 1)) ≤ α at hh
    simpa only [mul_comm d] using hh
  refine ⟨d ^ 2, by positivity, ?_⟩
  intro R r hR _hr hrR
  have hroot : Real.sqrt (r * (d ^ 2 * R)) ≤ J * d * R := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ J * d * R)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (J * R) * (d ^ 2 * R) := mul_le_mul_of_nonneg_right hrR (by positivity)
      _ ≤ (J * d * R) ^ 2 := by
        have hJJ : J ≤ J ^ 2 := by
          have hNonneg : 0 ≤ J := by positivity
          nlinarith only [mul_nonneg hNonneg (sub_nonneg.mpr hJ)]
        nlinarith only [mul_le_mul_of_nonneg_right hJJ (show 0 ≤ d ^ 2 * R ^ 2 by positivity)]
  have hdd : d ^ 2 ≤ d := by nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
  calc
    _ ≤ C * (J * d * R + d * R) :=
      mul_le_mul_of_nonneg_left (add_le_add hroot (mul_le_mul_of_nonneg_right hdd hR)) hC.le
    _ = C * (J + 1) * d * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdα hR

private theorem sc_tight_far_index_bound {H n w X Y l : ℝ}
    (hH : 0 < H) (hn : 1 ≤ n) (hw : 0 ≤ w) (hwn : w ≤ n) (hl : 0 ≤ l)
    {t N i j : ℝ} (ht : |t| ≤ 2) (hN₀ : 0 ≤ N) (hN : N ≤ H * n)
    (hi : w * X = i) (hj : w * Y = j - t * N) :
    let R := n + w * |X - Y| + l + (|X| + |Y|)
    (1 + l + |i| + |j|) ^ (1 / 4 : ℝ) ≤ (3 + 2 * H) * R := by
  intro R
  let S := |X| + |Y|
  have hSn : 0 ≤ S := by dsimp [S]; positivity
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hn, hl, hSn, mul_nonneg hw (abs_nonneg (X - Y))]
  have hnR : n ≤ R := by dsimp [R]; linarith only [hl, hSn, mul_nonneg hw (abs_nonneg (X - Y))]
  have hlR : l ≤ R := by
    dsimp [R]
    linarith only [hn, hSn, mul_nonneg hw (abs_nonneg (X - Y))]
  have hSR : S ≤ R := by
    dsimp [R]
    linarith only [hn, hl, mul_nonneg hw (abs_nonneg (X - Y))]
  have hij : |i| + |j| ≤ w * S + 2 * H * n := by
    have h := abs_add_le (w * Y) (t * N)
    rw [show w * Y + t * N = j by rw [hj, sub_add_cancel]] at h
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg hN₀] at h
    rw [← hi, abs_mul, abs_of_nonneg hw]
    dsimp [S]
    linarith only [h, mul_le_mul_of_nonneg_right ht hN₀,
      mul_le_mul_of_nonneg_left hN (show (0 : ℝ) ≤ 2 by norm_num),
      show w * (|X| + |Y|) = w * |X| + w * |Y| by ring]
  let K := 3 + 2 * H
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hH]
  have hKR : 1 ≤ K * R := one_le_mul_of_one_le_of_one_le hK hR
  have hDD : 1 + l + |i| + |j| ≤ (K * R) ^ (2 : ℕ) := by
    have hh := mul_le_mul (hwn.trans hnR) hSR hSn (zero_le_one.trans hR)
    have hR_sq : R ≤ R ^ 2 :=
      by nlinarith only [mul_nonneg (zero_le_one.trans hR) (sub_nonneg.mpr hR)]
    have hHR := mul_le_mul_of_nonneg_left (hnR.trans hR_sq) (show 0 ≤ 2 * H by positivity)
    have hfirst : 1 + l + |i| + |j| ≤ K * R ^ (2 : ℕ) := by
      dsimp only [K]
      nlinarith only [hij, hh, hHR, hlR, hR, hR_sq]
    have hKR' : R ≤ K * R := le_mul_of_one_le_left (zero_le_one.trans hR) hK
    calc
      _ ≤ K * R ^ (2 : ℕ) := hfirst
      _ = (K * R) * R := by ring
      _ ≤ (K * R) ^ (2 : ℕ) := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_left hKR' (zero_le_one.trans hKR)
  calc
    _ ≤ ((K * R) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hDD (by norm_num)
    _ = (K * R) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans hKR)]
      norm_num
    _ ≤ _ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hKR
        (by norm_num : (1 / 2 : ℝ) ≤ 1)

private theorem sc_tight_far_point (a b : ℤ) : point (vtx a b) = pt2 a b := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    rfl

theorem sc_tight_measure_far (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    {H q : ℝ} (hH : 0 < H) (hq : 0 < q) :
    ∃ (B b β ε : ℝ) (n₂ : ℕ), 0 < B ∧ 0 < b ∧ 0 < β ∧ 0 < ε ∧
    ∀ (c : ScStripFrame), n₂ ≤ c.n → |c.t| ≤ 2 → c.width μ ≤ ε * c.n →
      q ≤ c.Q → q * c.Q ≤ c.width μ →
      ∀ (o : Vertex 1) (N : ℕ), 2 ≤ N → (N : ℝ) ≤ H * c.n → ∀ l : ℝ, 0 ≤ l →
        P {ω | ∃ i j : ℤ,
          c.n / 2 < c.width μ * |c.startHeight μ i - c.endHeight μ N j| ∧
          c.freeKernel μ o N ω i j <
            β * |c.startHeight μ i - c.endHeight μ N j| -
              l - (|c.startHeight μ i| + |c.endHeight μ N j|) / 4} ≤
          ENNReal.ofReal (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ)))) := by
  have hW := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨C, hC, htail⟩ := measure_abs_passageTime_sub_integral_gt_le F hW
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F hW
  have hStrict := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  let η := (6 * H + 1)⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨κ, u₀, hκ, hu₀, hgap⟩ := sc_exists_shape_gap μ hStrict η hη
  let β := κ * q / 4
  have hβ : 0 < β := by dsimp [β]; positivity
  let α := min (κ / 12) (q / 4)
  have hα : 0 < α := lt_min (by positivity) (by positivity)
  have hακ : α ≤ κ / 12 := min_le_left _ _
  have hαq : α ≤ q / 4 := min_le_right _ _
  obtain ⟨δ, hδ, hscale⟩ := sc_tight_far_concentration_scale hC hα
    (show 1 ≤ 3 * H + 1 by linarith only [hH])
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge δ⁻¹
  let b := δ / (3 + 2 * H)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨B, hB, hsum⟩ := sc_tight_exists_sum_bound P one_pos hb
  refine ⟨B, b / 3, β, min u₀ 1, n₂, hB, by positivity, hβ, lt_min hu₀ one_pos, ?_⟩
  intro c hn ht hwε hqQ hqw o N hN hHN l hl
  have hn₁ : (1 : ℝ) ≤ c.n := by exact_mod_cast c.hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let w := c.width μ
  have hw : 0 < w := (scWidth_spec μ hn₀ c.hQ c.t).1
  have hu : w / c.n ≤ u₀ := (div_le_iff₀ hn₀).2
    (hwε.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le))
  have hwn : w ≤ c.n :=
    hwε.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right u₀ 1) hn₀.le)
  let E (i j : ℤ) : Set (Config 1) := {ω |
    c.n / 2 < w * |c.startHeight μ i - c.endHeight μ N j| ∧
    c.freeKernel μ o N ω i j < β * |c.startHeight μ i - c.endHeight μ N j| -
      l - (|c.startHeight μ i| + |c.endHeight μ N j|) / 4}
  have hE (i j : ℤ) : P (E i j) ≤ ENNReal.ofReal
      (1 * Real.exp (-(b * (1 + l + |(i : ℝ)| + |(j : ℝ)|) ^ (1 / 4 : ℝ)))) := by
    let X := c.startHeight μ i
    let Y := c.endHeight μ N j
    let D := w * |X - Y|
    by_cases hfar : (c.n : ℝ) / 2 < D
    swap
    · simp [E, show ¬ (c.n : ℝ) / 2 < w * |X - Y| from hfar, X, Y]
    let k : ℤ := j - i
    let S := |X| + |Y|
    let R := (c.n : ℝ) + D + l + S
    let L := (N : ℝ) + |(k : ℝ)|
    let p := o + vtx 0 i
    let z := o + vtx N j
    have hi : w * X = i := by
      dsimp [X, ScStripFrame.startHeight, w]
      exact mul_div_cancel₀ _ hw.ne'
    have hj : w * Y = (j : ℝ) - c.t * N := by
      dsimp [Y, ScStripFrame.endHeight, w]
      exact mul_div_cancel₀ _ hw.ne'
    have hD : D = |(k : ℝ) - c.t * N| := by
      dsimp only [D]
      rw [abs_sub_comm X Y, ← abs_of_pos hw, ← abs_mul, mul_sub, hi, hj, Int.cast_sub]
      congr 1
      ring
    have hnD : (c.n : ℝ) ≤ 2 * D := by linarith only [hfar]
    have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have htN : |c.t * N| ≤ 2 * N := by
      rw [abs_mul, abs_of_nonneg hN₀]
      exact mul_le_mul_of_nonneg_right ht hN₀
    have hDL : D ≤ 2 * L := by
      rw [hD]
      have h := abs_sub (k : ℝ) (c.t * N)
      dsimp [L]
      linarith only [h, htN, abs_nonneg (k : ℝ)]
    have hLD : L ≤ 3 * H * c.n + D := by
      have h := abs_add_le ((k : ℝ) - c.t * N) (c.t * N)
      rw [sub_add_cancel, ← hD] at h
      dsimp [L]
      linarith only [h, htN, hHN, show 3 * H * (c.n : ℝ) = 3 * (H * c.n) by ring]
    have hηL : η * L ≤ D := by
      dsimp only [η]
      rw [← div_eq_inv_mul, div_le_iff₀ (show 0 < 6 * H + 1 by positivity)]
      have hh := mul_le_mul_of_nonneg_left hnD (show 0 ≤ 3 * H by positivity)
      nlinarith only [hh, hLD]
    have hgap' := hgap c.t (w / c.n) N k ht (div_pos hw hn₀) hu hN₀
      (by simpa only [abs_of_nonneg hN₀, ← hD] using hηL)
    have hdiff : z - p = vtx N k := by
      ext
      · simp [p, z, vtx]
      · simp [p, z, vtx, k, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    have hlinear : scLinear μ c.t (c.secant μ) (z - p) =
        (N : ℝ) * slopeCost μ c.t + symmSecant μ c.t (w / c.n) * ((k : ℝ) - c.t * N) := by
      rw [hdiff]
      simp only [scLinear, ScStripFrame.secant, w, vtx, Int.cast_natCast]
    have hpoint : point z - point p = pt2 N k := by
      rw [← point_sub, hdiff, sc_tight_far_point, Int.cast_natCast]
    have hzge : ‖point z - point p‖ ≤ L := by
      rw [← point_sub, hdiff]
      have h := reg_vtx_norm_sub_le 0 (N : ℤ) 0 k
      simpa only [show vtx 0 0 = 0 by rfl, point_zero, Int.cast_zero, Int.cast_natCast, sub_zero,
        abs_of_nonneg hN₀]
        using h
    have hpz : p ≠ z := by
      intro h
      have hh := congrArg Prod.fst h
      simp only [p, z, Prod.fst_add, vtx, add_zero, left_eq_add] at hh
      omega
    have hmean' := (hmean P hP μ hμ p z hpz).1
    rw [hpoint] at hmean'
    rw [abs_of_nonneg hN₀, ← hlinear] at hgap'
    change _ + κ * L ≤ _ at hgap'
    have hQR : c.Q * (β * |X - Y|) ≤ κ / 2 * L := by
      have hh := mul_le_mul_of_nonneg_right hqw (show 0 ≤ κ / 4 * |X - Y| by positivity)
      have hdL := mul_le_mul_of_nonneg_left hDL (show 0 ≤ κ / 4 by positivity)
      dsimp only [D] at hdL
      dsimp only [β]
      nlinarith only [hh, hdL]
    have hR₀ : 0 ≤ R := by dsimp [R, D, S]; positivity
    have hR : (c.n : ℝ) ≤ R := by
      dsimp [R, D, S]
      linarith only [mul_nonneg hw.le (abs_nonneg (X - Y)), hl, abs_nonneg X, abs_nonneg Y]
    have hrR : ‖point z - point p‖ ≤ (3 * H + 1) * R := calc
      _ ≤ L := hzge
      _ ≤ 3 * H * c.n + D := hLD
      _ ≤ _ := by
        have hDR : D ≤ R := by dsimp [R, S]; linarith only [hn₁, hl, abs_nonneg X, abs_nonneg Y]
        nlinarith only [hDR, mul_le_mul_of_nonneg_left hR (show 0 ≤ 3 * H by positivity)]
    have hv : 1 ≤ δ * R := by
      have hh : (n₂ : ℝ) ≤ c.n := by exact_mod_cast hn
      calc
        1 = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hn₂.trans (hh.trans hR)) hδ.le
    have hdev : α * R ≤ κ / 2 * L + c.Q * l + c.Q * (S / 4) := by
      have hs : (c.n : ℝ) + D ≤ 6 * L := by linarith only [hnD, hDL]
      have hs' := (mul_le_mul_of_nonneg_right hακ
        (show 0 ≤ (c.n : ℝ) + D by dsimp [D]; positivity)).trans
        (mul_le_mul_of_nonneg_left hs (show 0 ≤ κ / 12 by positivity))
      have hαQ : α ≤ c.Q / 4 :=
        hαq.trans (div_le_div_of_nonneg_right hqQ (by norm_num))
      have hαQ' : α ≤ c.Q := by linarith only [hαQ, c.hQ]
      dsimp only [R]
      linarith only [hs', mul_le_mul_of_nonneg_right hαQ' hl,
        mul_le_mul_of_nonneg_right hαQ (show 0 ≤ S by dsimp [S]; positivity),
        show α * ((c.n : ℝ) + D + l + S) = α * ((c.n : ℝ) + D) + α * l + α * S by ring,
        show κ / 12 * (6 * L) = κ / 2 * L by ring,
        show c.Q / 4 * S = c.Q * (S / 4) by ring]
    have hevent : E i j ⊆ {ω | C * (Real.sqrt (‖point z - point p‖ * (δ * R)) + δ * R) <
        |(passageTime ω p z : ℝ) - ∫ ω', (passageTime ω' p z : ℝ) ∂P|} := by
      intro ω hω
      have hbad : ((passageTime ω p z : ℝ) - scLinear μ c.t (c.secant μ) (z - p)) / c.Q <
          β * |X - Y| - l - S / 4 := hω.2
      have hbad' := (div_lt_iff₀ c.hQ).1 hbad
      have hshort : α * R < -((passageTime ω p z : ℝ) - ∫ ω', (passageTime ω' p z : ℝ) ∂P) := by
        linarith only [hbad', hQR, hmean', hgap', hdev, show
          (β * |X - Y| - l - S / 4) * c.Q = c.Q * (β * |X - Y|) - c.Q * l - c.Q * (S / 4) by ring]
      exact (hscale hR₀ (norm_nonneg _) hrR).trans_lt (hshort.trans_le (neg_le_abs _))
    refine ((measure_mono hevent).trans (htail P hP p z hpz _ hv)).trans ?_
    have hindex := sc_tight_far_index_bound hH hn₁ hw.le hwn hl ht hN₀ hHN hi hj
    change (1 + l + |(i : ℝ)| + |(j : ℝ)|) ^ (1 / 4 : ℝ) ≤ (3 + 2 * H) * R at hindex
    have hδR := mul_le_mul_of_nonneg_left hindex hb.le
    have hbδ : b * ((3 + 2 * H) * R) = δ * R := by dsimp [b]; field_simp
    rw [hbδ] at hδR
    rw [one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hδR))
  refine (measure_mono ?_).trans (hsum l hl E hE)
  rintro ω ⟨i, j, hnear, hbad⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hnear, hbad⟩⟩

end FPPLattice
