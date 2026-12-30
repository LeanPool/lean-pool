/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Geometry
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.PowTree.Tangent
import LeanPool.FPPFluctuations.Lattice.PowTree.Strip
import LeanPool.FPPFluctuations.Lattice.PowTree.Maximum
import LeanPool.FPPFluctuations.Lattice.PowTree.LevelSum
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! The final bounded strip steps from the rounded tree to all admissible terminal vertices. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

theorem powTree_card_window_le (c r : ℝ) (hr : 0 ≤ r) :
    ((Finset.Icc ⌈c - r⌉ ⌊c + r⌋).card : ℝ) ≤ 2 * r + 1 := by
  by_cases h : ⌈c - r⌉ ≤ ⌊c + r⌋
  · rw [← Int.cast_natCast, Int.card_Icc_of_le (a := ⌈c - r⌉) (b := ⌊c + r⌋) (by omega),
      Int.cast_sub, Int.cast_add, Int.cast_one]
    linarith only [Int.floor_le (c + r), Int.le_ceil (c - r)]
  · rw [Finset.Icc_eq_empty h, Finset.card_empty, Nat.cast_zero]
    positivity

theorem powTree_exists_terminal_envelope
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n J : ℕ), 8 ≤ n →
      8 ≤ corDyadicScale n J → corDyadicScale n J < 16 →
      ∀ (t w : ℝ), |t| ≤ 3 / 2 → 1 ≤ w → w ≤ n / 4 → ∀ k : ℤ,
        let l := t - w / (2 * n)
        let u := t + w / (2 * n)
        ∃ V : Config 1 → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
          (∫ ω, V ω ∂P) ≤ K * ((J : ℝ) + 2) ^ 2 ∧
          ∀ y : ℤ, |(y : ℝ) - k - n * t| ≤ w / 2 →
            ∃ i < 2 ^ J, ∀ ω,
              let b := powTreeVertex n k l u J i
              b.1 + 2 ≤ n ∧
                (stripTime b.1 n ω b (vtx n y)).toReal -
                  powTangent μ t (point (vtx n y) - point b) ≤ V ω := by
  classical
  obtain ⟨A, D, hA, hD, hpath⟩ := powTree_strip_path_tail F hexp P hP
  obtain ⟨K, hK, hmax⟩ := powTree_exists_maximum_envelope P
  obtain ⟨b, hb, hi⟩ := hexp
  have hF := integrable_coe_of_exp hb hi
  let M := μ.val (pt2 0 1)
  have hM : 0 ≤ M := apply_nonneg _ _
  refine ⟨K * D * 16 + 46 * A + 60 * M, by positivity, ?_⟩
  intro n J hn hs₀ hs₁ t w ht hw hwn k
  dsimp only
  let l := t - w / (2 * n)
  let u := t + w / (2 * n)
  let s := corDyadicScale n J
  let a := round (powTreeColumn n J)
  let m := (n - a : ℤ).toNat
  let c := (k : ℝ) + n * t
  let I := Finset.Icc ⌈c - w / 2⌉ ⌊c + w / 2⌋
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwidth : 0 < w / (2 * n) := by positivity
  have hlu : l < u := by dsimp [l, u]; linarith only [hwidth]
  have hwind (y : ℤ) : y ∈ I ↔ |(y : ℝ) - k - n * t| ≤ w / 2 := by
    dsimp only [I]
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    dsimp [c]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hscol : |(n : ℝ) - a - s| ≤ 1 / 2 := by
    have hh := abs_sub_round (powTreeColumn n J)
    change |(n : ℝ) - s - a| ≤ 1 / 2 at hh
    rwa [sub_right_comm] at hh
  have hcol : a + 2 ≤ (n : ℤ) := by
    have hh : (2 : ℝ) ≤ ((n - a : ℤ) : ℝ) := by
      push_cast
      linarith only [(abs_le.mp hscol).1, hs₀]
    have hh' : (2 : ℤ) ≤ n - a := by exact_mod_cast hh
    omega
  have hmZ : (m : ℤ) = n - a := Int.toNat_of_nonneg (by omega)
  have ham : a + (m : ℤ) = n := by omega
  have hmR : (m : ℝ) = (n : ℝ) - a := by exact_mod_cast hmZ
  have hm : 2 ≤ m := by omega
  have hm' : (m : ℝ) ≤ 17 := by
    rw [hmR]
    linarith only [(abs_le.mp hscol).2, hs₁]
  obtain ⟨hl, hu⟩ := powTree_boundary_slopes (show 1 ≤ n by omega) ht (by linarith) hwn
  have hcover (y : ℤ) (hy : y ∈ I) : ∃ i < 2 ^ J,
      |(y : ℝ) - (round (powTreeHeight n k l u J i) : ℤ)| ≤ 27 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp ((hwind y).mp hy)
    have hnl : (n : ℝ) * l = n * t - w / 2 := by dsimp [l]; field_simp
    have hnu : (n : ℝ) * u = n * t + w / 2 := by dsimp [u]; field_simp
    obtain ⟨i, hii, v, hv, he⟩ := powTree_terminal_coverage hnR hlu
      (show (k : ℝ) + n * l ≤ y by linarith only [hnl, h₁])
      (show (y : ℝ) ≤ k + n * u by linarith only [hnu, h₂]) J
    have hv' : |v| ≤ 13 / 8 := abs_le.mpr
      ⟨(abs_le.mp hl).1.trans hv.1, hv.2.trans (abs_le.mp hu).2⟩
    refine ⟨i, hii, ?_⟩
    let x := powTreeHeight n k l u J i
    calc
      _ = |((y : ℝ) - x) + (x - (round x : ℤ))| := by dsimp only [x]; ring_nf
      _ ≤ |(y : ℝ) - x| + |x - (round x : ℤ)| := abs_add_le ..
      _ ≤ 16 * (13 / 8) + 1 / 2 := by
        change |(y : ℝ) - powTreeHeight n k l u J i| + _ ≤ _
        rw [he, abs_mul, abs_of_nonneg (show 0 ≤ s by linarith)]
        exact add_le_add (mul_le_mul hs₁.le hv' (abs_nonneg _) (by norm_num))
          (abs_sub_round _)
      _ ≤ _ := by norm_num
  let idx (y : ℤ) := if hy : y ∈ I then (hcover y hy).choose else 0
  have hidx (y : ℤ) (hy : y ∈ I) : idx y < 2 ^ J ∧
      |(y : ℝ) - (round (powTreeHeight n k l u J (idx y)) : ℤ)| ≤ 27 := by
    dsimp only [idx]
    rw [dite_eq_left hy]
    exact (hcover y hy).choose_spec
  let i₀ y := round (powTreeHeight n k l u J (idx y))
  let C₀ := 46 * A
  let Y y ω := (stripTime a (a + m) ω (vtx a (i₀ y)) (vtx (a + m) y)).toReal - C₀
  let d := 4 * ((J : ℝ) + 2)
  have hd : 1 ≤ d := by dsimp [d]; linarith only [Nat.cast_nonneg (α := ℝ) J]
  have hcard : (I.card : ℝ) ≤ Real.exp d := by
    have h := powTree_card_window_le c (w / 2) (by positivity)
    have hN : (n : ℝ) < 16 * (2 : ℝ) ^ J :=
      (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ J)).mp hs₁
    have hpow : 16 * (2 : ℝ) ^ J ≤ Real.exp d := by
      rw [show (16 : ℝ) * 2 ^ J = 2 ^ (J + 4) by rw [pow_add]; norm_num; ring]
      have h := powTree_card_exp_le (J + 3)
      change (2 : ℝ) ^ (J + 3 + 1) ≤ _
      refine h.trans (Real.exp_le_exp.mpr ?_)
      dsimp [d]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) J]
    exact (h.trans (by linarith only [hwn, hnR, show (8 : ℝ) ≤ n by exact_mod_cast hn])).trans
      (hN.le.trans hpow)
  have hY (y : ℤ) : Integrable (Y y) P :=
    (powTree_integrable_strip F hF P hP hm a (i₀ y) y).sub (integrable_const _)
  have htY (y : ℤ) (hy : y ∈ I) (x : ℝ) (hx : 1 ≤ x) :
      P {ω | D * x ^ 2 < Y y ω} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    have hh := (hidx y hy).2
    have hA' : A * ((m : ℝ) + |(y : ℝ) - i₀ y| + 2) ≤ C₀ := by
      dsimp only [C₀]
      rw [mul_comm (46 : ℝ) A]
      apply mul_le_mul_of_nonneg_left _ hA.le
      change |(y : ℝ) - i₀ y| ≤ 27 at hh
      linarith only [hm', hh]
    refine (measure_mono ?_).trans (hpath m hm a (i₀ y) y x hx)
    intro ω hω
    change D * x ^ 2 < _ - C₀ at hω
    have hh := lt_sub_iff_add_lt.mp hω
    exact (add_le_add_left hA' _).trans_lt (by linarith only [hh])
  obtain ⟨V, hV, hV₀, hVmean, hVle⟩ :=
    hmax I Y hD hd hcard (fun y _ => hY y) htY
  refine ⟨fun ω => V ω + (C₀ + 60 * M), hV.add (integrable_const _),
    fun ω => add_nonneg (hV₀ ω) (by dsimp [C₀]; positivity), ?_, ?_⟩
  · rw [integral_add hV (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hJ : 1 ≤ ((J : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) J])
    dsimp [d, C₀] at hVmean ⊢
    have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 46 * A + 60 * M by positivity)
    nlinarith only [hVmean, h]
  · intro y hy
    have hyI := (hwind y).mpr hy
    refine ⟨idx y, (hidx y hyI).1, fun ω => ⟨hcol, ?_⟩⟩
    have hdisp : |((y : ℝ) - i₀ y) - t * m| ≤ 60 := by
      calc
        _ ≤ |(y : ℝ) - i₀ y| + |t * m| := abs_sub _ _
        _ ≤ 27 + (3 / 2) * 17 := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ) by positivity)]
          exact add_le_add (hidx y hyI).2 (mul_le_mul ht hm' (Nat.cast_nonneg _) (by norm_num))
        _ ≤ _ := by norm_num
    have htan : -(60 * M) ≤ powTangent μ t (pt2 m ((y : ℝ) - i₀ y)) := by
      rw [powTree_tangent_pt2]
      have hg : 0 ≤ (m : ℝ) * slopeCost μ t := mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      have hd' := mul_le_mul (powTree_abs_deriv_le μ t) hdisp (abs_nonneg _) hM
      rw [← abs_mul] at hd'
      have hmin := (abs_le.mp hd').1
      linarith only [hg, hmin]
    change (stripTime a n ω (vtx a (i₀ y)) (vtx n y)).toReal -
      powTangent μ t (point (vtx n y) - point (vtx a (i₀ y))) ≤ _
    rw [← ham, powTree_point_vtx_sub]
    simp only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
    have hh := hVle y hyI ω
    change (stripTime a (a + m) ω (vtx a (i₀ y)) (vtx (a + m) y)).toReal - C₀ ≤ V ω at hh
    linarith only [hh, htan]

end FPPLattice
