/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScTightGlobal.Sum
import LeanPool.FPPFluctuations.Lattice.ScExtend
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! The free kernel lower tail for chords with small physical transverse displacement. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem sc_tight_mesh {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    ∃ k : ℤ, |x - θ * k| ≤ θ := by
  have hlo := (le_div_iff₀ hθ).1 (Int.floor_le (x / θ))
  have hhi := (div_lt_iff₀ hθ).1 (Int.lt_floor_add_one (x / θ))
  refine ⟨⌊x / θ⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hlo, hθ, mul_comm ((⌊x / θ⌋ : ℤ) : ℝ) θ]
  · linarith only [hhi, show (((⌊x / θ⌋ : ℤ) : ℝ) + 1) * θ = θ * ↑⌊x / θ⌋ + θ by ring]

private theorem sc_tight_mesh_abs {θ X : ℝ} {i : ℤ} (hθ : 0 < θ)
    (hi : |X - θ * i| ≤ θ) : θ * |(i : ℝ)| ≤ |X| + θ := by
  have h := abs_sub X (X - θ * i)
  rw [sub_sub_cancel, abs_mul, abs_of_pos hθ] at h
  linarith only [h, hi]

private theorem sc_tight_mesh_difference {θ X Y : ℝ} {i j : ℤ}
    (hi : |X - θ * i| ≤ θ) (hj : |Y - θ * j| ≤ θ) :
    |(Y - X) - (θ * j - θ * i)| ≤ 2 * θ := by
  rw [show (Y - X) - (θ * (j : ℝ) - θ * i) = (Y - θ * j) - (X - θ * i) by ring]
  exact (abs_sub _ _).trans (by linarith only [hi, hj])

private theorem sc_tight_pairWeight_le {ρ H r y D : ℝ} (hρ : 0 < ρ)
    (hH : 0 < H) (hr : 2 ≤ r) (hr' : r ≤ H + 2) (hD : 1 ≤ D) (hyD : |y| ≤ D) :
    1 + scPairWeight ρ r y ≤ (1 + 2 * (H + 2)) * Real.sqrt D := by
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hrpow {a : ℝ} (ha : a ≤ 1) : r ^ a ≤ H + 2 :=
    (Real.rpow_le_rpow_of_exponent_le hr₁ ha).trans (by simpa only [Real.rpow_one] using hr')
  have hm : max 1 (r ^ ((1 - ρ) / 4)) ≤ H + 2 :=
    max_le (by linarith only [hH]) (hrpow (by linarith only [hρ]))
  have hroot : 1 ≤ Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
  have ht : scTimeFactor ρ r ≤ H + 2 := by
    unfold scTimeFactor
    rw [ite_eq_right (by linarith only [hr] : ¬r ≤ 1)]
    exact hrpow (by linarith only [hρ])
  have hs : max 1 (r ^ ((1 - ρ) / 4)) * Real.sqrt |y| ≤ (H + 2) * Real.sqrt D :=
    mul_le_mul hm (Real.sqrt_le_sqrt hyD) (Real.sqrt_nonneg _) (by positivity)
  have hc := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 1 + (H + 2) by positivity)
  unfold scPairWeight
  linarith only [ht, hs, hc, show (1 + 2 * (H + 2)) * Real.sqrt D =
    (1 + (H + 2)) * Real.sqrt D + (H + 2) * Real.sqrt D by ring]

private theorem sc_tight_near_error {C K θ x b D : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hx : 1 ≤ x) (hb : 0 < b) (hb' : b ≤ 1)
    (hbudget : C * K * b ≤ θ / 16) (hD : 1 ≤ D) (hv : 1 ≤ b * D ^ (1 / 4 : ℝ))
    {W : ℝ} (hW : 1 + W ≤ K * Real.sqrt D) :
    C * max (b * D ^ (1 / 4 : ℝ) / x) ((b * D ^ (1 / 4 : ℝ) / x) ^ 2) * (1 + W)
      ≤ θ * D / 16 := by
  let v := b * D ^ (1 / 4 : ℝ)
  have hv₀ := zero_lt_one.trans_le hv
  have hx₀ := zero_lt_one.trans_le hx
  have hxv : v / x ≤ v := div_le_self hv₀.le hx
  have hvv : v ≤ v ^ 2 := by nlinarith only [hv, mul_nonneg hv₀.le (sub_nonneg.mpr hv)]
  have hmax : max (v / x) ((v / x) ^ 2) ≤ v ^ 2 :=
    max_le (hxv.trans hvv) (pow_le_pow_left₀ (div_nonneg hv₀.le hx₀.le) hxv 2)
  have hmax₀ : 0 ≤ max (v / x) ((v / x) ^ 2) := (sq_nonneg _).trans (le_max_right _ _)
  have hroot : (D ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt D := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hD), Real.sqrt_eq_rpow]
    norm_num
  have hb_sq : b ^ 2 ≤ b := by nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hb')]
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ C * max (v / x) ((v / x) ^ 2) * (K * Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg hC.le hmax₀)
    _ ≤ C * v ^ 2 * (K * Real.sqrt D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hC.le) (by positivity)
    _ = C * K * b ^ 2 * D := by
      dsimp only [v]
      rw [mul_pow, hroot]
      calc
        _ = C * K * b ^ 2 * (Real.sqrt D ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt hD₀]
    _ ≤ θ * D / 16 := by
      have hh := (mul_le_mul_of_nonneg_left hb_sq (mul_nonneg hC.le hK.le)).trans hbudget
      calc
        _ ≤ (θ / 16) * D := mul_le_mul_of_nonneg_right hh hD₀
        _ = _ := by ring

theorem sc_tight_measure_near (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2) {H q : ℝ} (hH : 0 < H) (hq : 0 < q) :
    ∃ (B b ε L : ℝ) (n₁ : ℕ), 0 < B ∧ 0 < b ∧ 0 < ε ∧ 0 ≤ L ∧ 2 ≤ n₁ ∧
    ∀ (c : ScStripFrame) (A x : ℝ), n₁ ≤ c.n → 1 ≤ A → 1 ≤ x → |c.t| ≤ 2 →
      ScRecordTail P μ ρ c.n A → c.Q = envelopeB μ ρ (A * x) c.n c.t →
      c.width μ ≤ ε * c.n → q ≤ c.Q →
      ∀ (o : Vertex 1) (N : ℕ), (N : ℝ) ≤ H * c.n → ∀ l : ℝ, L ≤ l →
        P {ω | ∃ i j : ℤ,
          c.width μ * |c.startHeight μ i - c.endHeight μ N j| ≤ c.n / 2 ∧
          c.freeKernel μ o N ω i j <
            |c.startHeight μ i - c.endHeight μ N j| -
              l - (|c.startHeight μ i| + |c.endHeight μ N j|) / 4} ≤
          ENNReal.ofReal (B * Real.exp (-(b * (1 + l) ^ (1 / 4 : ℝ)))) := by
  obtain ⟨C, θ₀, hC, hθ₀, hext⟩ := sc_extend_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ' 1
    one_pos
  let θ := min θ₀ 1
  have hθ : 0 < θ := lt_min hθ₀ one_pos
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  obtain ⟨n₁, ε₁, hn₁, hε₁, htail⟩ :=
    hext θ 1 hθ (min_le_left _ _) one_pos le_rfl
  let K := 1 + 2 * (H + 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let b := min 1 (θ / (16 * (C * K)))
  have hb : 0 < b := lt_min one_pos (by positivity)
  have hb' : b ≤ 1 := min_le_left _ _
  have hbudget : C * K * b ≤ θ / 16 := by
    have hh := (le_div_iff₀ (show 0 < 16 * (C * K) by positivity)).1
      (min_le_right 1 (θ / (16 * (C * K))))
    linarith only [hh, show b * (16 * (C * K)) = 16 * (C * K * b) by ring]
  obtain ⟨B, hB, hsum⟩ := sc_tight_exists_sum_bound P hC hb
  let L := (b⁻¹) ^ (4 : ℕ) + (2 * θ + 2 * (H + 2) + C * θ + C / q + 1) * 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨B, b / 3, min ε₁ (1 / 4), L, n₁, hB, by positivity, lt_min hε₁ (by norm_num),
    hL, hn₁, ?_⟩
  intro c A x hn hA hx ht hreg hQ hwε hqQ o N hN l hl
  have hl₀ := hL.trans hl
  have hnR : 0 < (c.n : ℝ) := by exact_mod_cast (show 0 < c.n by omega)
  let w := c.width μ
  obtain ⟨hw, hspec⟩ := scWidth_spec μ hnR c.hQ c.t
  change 0 < w at hw
  change (c.n : ℝ) * secondDiff μ c.t (w / c.n) = c.Q at hspec
  have hd : 0 < secondDiff μ c.t (w / c.n) := by
    rw [← mul_pos_iff_of_pos_left hnR, hspec]
    exact c.hQ
  let r := (N : ℝ) / c.n + 2
  have hr : 2 ≤ r := by dsimp [r]; exact le_add_of_nonneg_left (by positivity)
  have hr' : r ≤ H + 2 := by
    dsimp [r]
    linarith only [(div_le_iff₀ hnR).2 hN]
  let y (i : ℤ) := θ * i
  let D (i j : ℤ) := 1 + l + |(i : ℝ)| + |(j : ℝ)|
  let v (i j : ℤ) := b * D i j ^ (1 / 4 : ℝ)
  have hD (i j : ℤ) : 1 ≤ D i j := by
    dsimp [D]
    linarith only [hl₀, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
  have hv (i j : ℤ) : 1 ≤ v i j := by
    have hbase : b⁻¹ ^ (4 : ℕ) ≤ D i j := by
      dsimp [D]
      have h : b⁻¹ ^ (4 : ℕ) ≤ L := by
        dsimp [L]
        exact le_add_of_nonneg_right (by positivity)
      linarith only [h.trans hl, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ b⁻¹ ^ (4 : ℕ)) hbase
      (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ b⁻¹)] at hp
    norm_num at hp
    dsimp only [v]
    calc
      1 = b * b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hb.le
  let τ (i j : ℤ) := c.t + w / c.n * ((y j - y i) / r)
  let E (i j : ℤ) : Set (Config 1) :=
    if |τ i j| ≤ 5 / 2 then
      {ω | ∃ p₁ p₂ : Vertex 1,
        |scCoordR c.n (p₁ - o) - 0| ≤ θ ∧ |scCoordY c.t w (p₁ - o) - y i| ≤ θ ∧
        |scCoordR c.n (p₂ - o) - (N : ℝ) / c.n| ≤ θ ∧
        |scCoordY c.t w (p₂ - o) - y j| ≤ θ ∧
        ((passageTime ω p₁ p₂ : ℝ) - scLinear μ c.t (c.secant μ) (p₂ - p₁)) / c.Q <
          r * reducedSlopeCost μ c.t (w / c.n) ((y j - y i) / r) - C * θ -
          C * max (v i j / x) ((v i j / x) ^ 2) * (1 + scPairWeight ρ r (y j - y i)) - C / c.Q}
    else ∅
  have hE (i j : ℤ) : P (E i j) ≤ ENNReal.ofReal (C * Real.exp (-(v i j))) := by
    by_cases h : |τ i j| ≤ 5 / 2
    · have hsmall : w ≤ ε₁ * c.n := hwε.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
      have hs := htail c.n A x c.t 1 hn le_rfl le_rfl hA hx ht hreg
        (by rwa [← hQ]) o 0 (y i) ((N : ℝ) / c.n) (y j)
        (by simp only [one_mul, sub_zero]; linarith only [hr])
        (by simpa only [← hQ, sub_zero, mul_one, τ, w, ScStripFrame.width, r] using h) (v i j) (hv
          i j)
      dsimp only [E]
      rw [ite_eq_left h]
      simpa only [← hQ, one_mul, sub_zero, mul_one, Real.one_rpow, ScStripFrame.secant,
        ScStripFrame.width, r, w] using hs
    · simp [E, h]
  refine (measure_mono ?_).trans (hsum l hl₀ E hE)
  rintro ω ⟨i, j, hnear, hbad⟩
  let X := c.startHeight μ i
  let Y := c.endHeight μ N j
  change w * |X - Y| ≤ _ at hnear
  change c.freeKernel μ o N ω i j < |X - Y| - l - (|X| + |Y|) / 4 at hbad
  obtain ⟨k, hk⟩ := sc_tight_mesh hθ X
  obtain ⟨m, hm⟩ := sc_tight_mesh hθ Y
  let z := y m - y k
  have hdist : |(Y - X) - z| ≤ 2 * θ := sc_tight_mesh_difference hk hm
  have hz₁ : |z| ≤ |Y - X| + 2 * θ := by
    have hh := abs_sub (Y - X) ((Y - X) - z)
    rw [sub_sub_cancel] at hh
    linarith only [hh, hdist]
  have hz₂ : |X - Y| ≤ |z| + 2 * θ := by
    rw [abs_sub_comm X Y]
    have hh := abs_add_le z ((Y - X) - z)
    rw [show z + (Y - X - z) = Y - X by ring] at hh
    linarith only [hh, hdist]
  have hwsmall : w ≤ (1 / 4 : ℝ) * c.n :=
    hwε.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnR.le)
  have hphysical : w * |z| ≤ (c.n : ℝ) := by
    rw [abs_sub_comm Y X] at hz₁
    have hh := mul_le_mul_of_nonneg_left hz₁ hw.le
    have hθw := mul_le_mul_of_nonneg_right hθ₁ hw.le
    linarith only [hh, hθw, hwsmall, hnear, show w * (|X - Y| + 2 * θ) =
      w * |X - Y| + 2 * (θ * w) by ring]
  have hr₀ : 0 < r := by linarith only [hr]
  have hangle : |τ k m| ≤ 5 / 2 := by
    have hh : |w / c.n * (z / r)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (div_pos hw hnR), abs_div, abs_of_pos hr₀,
        div_mul_div_comm, div_le_iff₀ (mul_pos hnR hr₀)]
      calc
        _ ≤ (c.n : ℝ) := hphysical
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hr hnR.le]
    exact (abs_add_le _ _).trans (by linarith only [ht, hh])
  apply mem_iUnion.mpr
  refine ⟨k, mem_iUnion.mpr ⟨m, ?_⟩⟩
  dsimp only [E]
  rw [ite_eq_left hangle]
  have hshape := (reducedSlopeCost_bounds μ (div_pos hw hnR) hd).2.2.2.2.2 (z / r)
  have hshape' : |z| - 2 * r ≤ r * reducedSlopeCost μ c.t (w / c.n) (z / r) := by
    have hh := mul_le_mul_of_nonneg_left hshape hr₀.le
    rw [abs_div, abs_of_pos hr₀, mul_sub, mul_comm r (|z| / r), div_mul_cancel₀ _ hr₀.ne'] at hh
    simpa only [mul_comm r (2 : ℝ)] using hh
  have hzD : |z| ≤ D k m := calc
    _ ≤ |θ * (m : ℝ)| + |θ * (k : ℝ)| := abs_sub _ _
    _ ≤ |(m : ℝ)| + |(k : ℝ)| := by
      simp only [abs_mul, abs_of_pos hθ]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₁ (abs_nonneg (m
        : ℝ)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ₁ (abs_nonneg (k : ℝ)))
    _ ≤ _ := by dsimp [D]; linarith only [hl₀]
  have hpair := sc_tight_pairWeight_le hρ hH hr hr' (hD k m) hzD
  have herr := sc_tight_near_error hC hK hx hb hb' hbudget (hD k m) (hv k m) hpair
  have hmesh : θ * D k m ≤ 3 + l + |X| + |Y| := by
    have h₁ := sc_tight_mesh_abs hθ hk
    have h₂ := sc_tight_mesh_abs hθ hm
    have h₃ := mul_le_mul_of_nonneg_right hθ₁ (show 0 ≤ 1 + l by positivity)
    dsimp only [D]
    nlinarith only [h₁, h₂, h₃, hθ₁]
  have hallow : 2 * θ + 2 * r + C * θ + C / c.Q + 3 / 16 ≤ l / 2 := by
    have hq' := div_le_div_of_nonneg_left hC.le hq hqQ
    dsimp only [L] at hl
    linarith only [hl, hr', hq', show 0 ≤ b⁻¹ ^ (4 : ℕ) by positivity]
  have hfinal : c.freeKernel μ o N ω i j <
      r * reducedSlopeCost μ c.t (w / c.n) (z / r) - C * θ -
        C * max (v k m / x) ((v k m / x) ^ 2) * (1 + scPairWeight ρ r z) - C / c.Q := by
    change C * max (v k m / x) ((v k m / x) ^ 2) * (1 + scPairWeight ρ r z) ≤
      θ * D k m / 16 at herr
    linarith only [hbad, hz₂, hshape', herr, hmesh, hallow, hl₀, abs_nonneg X, abs_nonneg Y]
  refine ⟨o + vtx 0 i, o + vtx N j, ?_, ?_, ?_, ?_, hfinal⟩
  · simpa [scCoordR, vtx] using hθ.le
  · simpa [scCoordY, vtx, X, ScStripFrame.startHeight, w, y] using hk
  · simpa only [add_sub_cancel_left, scCoordR, vtx, Int.cast_natCast, sub_self, abs_zero] using
    hθ.le
  · simpa only [add_sub_cancel_left, scCoordY, vtx, Int.cast_natCast, Y, ScStripFrame.endHeight, w,
    y]
      using hm

end FPPLattice
