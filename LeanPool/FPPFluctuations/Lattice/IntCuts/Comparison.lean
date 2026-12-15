/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Simultaneous free-to-strip comparison on the cut windows. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

theorem intCut_measure_comparison (P : Measure (Config 1)) (k : ℕ)
    (C Cp c A : ℝ) (hC : 0 < C) (hCp : 0 < Cp) (hc : 0 < c)
    (hpair : ∀ N : ℕ, 2 ≤ N → ∀ a i z : ℤ, |(z : ℝ) - i| ≤ 2 * N →
      P {ω | (passageTime ω (vtx a i) (vtx (a + N) z) : ℝ≥0∞) +
            ENNReal.ofReal (C * Real.log N ^ C) <
          stripTime a (a + N) ω (vtx a i) (vtx (a + N) z)} ≤
        ENNReal.ofReal (Cp * (N : ℝ) ^ (-3 : ℝ))) :
    ∀ᶠ N : ℕ in atTop, ∀ t w q : ℝ, ∀ hw : 0 < w, |t| ≤ 1 →
      c * (N : ℝ) ^ (1 / 10 : ℝ) ≤ q → A * w ≤ N / 2 →
      P {ω | ∃ (j : Fin k) (u v : ℤ),
        let a : ℤ := (j.val : ℤ) * N
        |intSpace t w hw a u| ≤ A ∧ |intSpace t w hw (a + N) v| ≤ A ∧
        (passageTime ω (vtx a u) (vtx (a + N) v) : ℝ≥0∞) + ENNReal.ofReal q <
          stripTime a (a + N) ω (vtx a u) (vtx (a + N) v)} ≤ ENNReal.ofReal (1 / 8) := by
  let D : ℝ := k * (2 * (k + 1) + 1) ^ 2 * Cp
  have he := (isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (div_pos hc hC)
  have hlim : Tendsto (fun n : ℕ => D * (n : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
        tendsto_natCast_atTop_atTop).const_mul D
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_natCast_atTop_atTop.eventually he,
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with N hN hlog hsmall
  intro t w q hw ht hq hAw
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hlogq : C * Real.log N ^ C ≤ q := by
    have hh : Real.log N ^ C ≤ (c / C) * (N : ℝ) ^ (1 / 10 : ℝ) := by
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN₀.le _)] using hlog)
    calc
      _ ≤ C * ((c / C) * (N : ℝ) ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hh hC.le
      _ = c * (N : ℝ) ^ (1 / 10 : ℝ) := by field_simp
      _ ≤ q := hq
  let B : ℤ := (k + 1 : ℕ) * (N : ℤ)
  let I := Finset.Icc (-B) B
  let S := Fin k × I × I
  let E (p : S) : Set (Config 1) :=
    let a : ℤ := (p.1.val : ℤ) * N
    let u : ℤ := p.2.1.val
    let v : ℤ := p.2.2.val
    if |(v : ℝ) - u| ≤ 2 * N then
      {ω | (passageTime ω (vtx a u) (vtx (a + N) v) : ℝ≥0∞) + ENNReal.ofReal q <
        stripTime a (a + N) ω (vtx a u) (vtx (a + N) v)}
    else ∅
  have hE (p : S) : P (E p) ≤ ENNReal.ofReal (Cp * (N : ℝ) ^ (-3 : ℝ)) := by
    dsimp only [E]
    split_ifs with hs
    · refine (measure_mono ?_).trans (hpair N hN ((p.1.val : ℤ) * N) _ _ hs)
      intro ω hω
      exact (add_le_add_right (ENNReal.ofReal_le_ofReal hlogq) _).trans_lt hω
    · rw [measure_empty]
      exact zero_le
  have hcover : {ω | ∃ (j : Fin k) (u v : ℤ),
        let a : ℤ := (j.val : ℤ) * N
        |intSpace t w hw a u| ≤ A ∧ |intSpace t w hw (a + N) v| ≤ A ∧
        (passageTime ω (vtx a u) (vtx (a + N) v) : ℝ≥0∞) + ENNReal.ofReal q <
          stripTime a (a + N) ω (vtx a u) (vtx (a + N) v)} ⊆ ⋃ p : S, E p := by
    rintro ω ⟨j, u, v, hu, hv, hbad⟩
    let a : ℤ := (j.val : ℤ) * N
    have hbound (x y : ℤ) (hx : |intSpace t w hw x y| ≤ A) :
        |(y : ℝ) - t * x| ≤ N / 2 := by
      have h : |((y : ℝ) - t * x) / w| ≤ A := hx
      rw [abs_div, abs_of_pos hw] at h
      exact ((div_le_iff₀ hw).1 h).trans hAw
    have huu := hbound a u hu
    have hvv := hbound (a + N) v hv
    have hsl : |(v : ℝ) - u| ≤ 2 * N := by
      have hh := abs_add_le ((v : ℝ) - t * ((a + N : ℤ) : ℝ))
        (-((u : ℝ) - t * (a : ℝ)))
      rw [abs_neg] at hh
      have hh' := hh.trans (add_le_add hvv huu)
      rw [show (v : ℝ) - t * ((a + N : ℤ) : ℝ) + -((u : ℝ) - t * a) =
        (v : ℝ) - u - t * N by push_cast; ring] at hh'
      calc
        _ ≤ |(v : ℝ) - u - t * N| + |t * N| := by
          simpa only [sub_add_cancel] using abs_add_le ((v : ℝ) - u - t * N) (t * N)
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hN₀.le]
          linarith only [hh', mul_le_mul_of_nonneg_right ht hN₀.le]
    have hmem (x y : ℤ) (hx : |(y : ℝ) - t * x| ≤ N / 2)
        (hx₀ : (0 : ℝ) ≤ x) (hxk : (x : ℝ) ≤ k * N) : y ∈ I := by
      have hh := abs_add_le ((y : ℝ) - t * x) (t * x)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg hx₀] at hh
      have hy : |(y : ℝ)| ≤ B := by
        have htx : |t| * (x : ℝ) ≤ k * N := by
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right ht hx₀).trans (by simpa using hxk)
        dsimp only [B]
        push_cast
        linarith only [hh, hx, htx, hN₀]
      have hY : |y| ≤ B := by exact_mod_cast hy
      exact Finset.mem_Icc.mpr (abs_le.mp hY)
    have hjk : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    have ha₀ : (0 : ℝ) ≤ a := by dsimp [a]; positivity
    have hae₀ : (0 : ℝ) ≤ (a + N : ℤ) := by push_cast; positivity
    have hae : ((a + N : ℤ) : ℝ) ≤ (k : ℝ) * N := by
      simpa only [a, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, one_mul] using
        mul_le_mul_of_nonneg_right hjk hN₀.le
    have hak : (a : ℝ) ≤ (k : ℝ) * N := by push_cast at hae; linarith only [hae, hN₀]
    refine mem_iUnion.mpr ⟨(j, ⟨u, hmem a u huu ha₀ hak⟩, ⟨v, hmem _ v hvv hae₀ hae⟩), ?_⟩
    simpa only [E, ite_eq_left hsl, Set.mem_ofPred_eq] using hbad
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hI : I.card = 2 * ((k + 1) * N) + 1 := by
    have h := Int.card_Icc_of_le (a := -B) (b := B) (by omega)
    have hh : (I.card : ℤ) = ((2 * ((k + 1) * N) + 1 : ℕ) : ℤ) := by
      change ((Finset.Icc (-B) B).card : ℤ) = _
      rw [h]
      push_cast
      dsimp [B]
      ring
    exact_mod_cast hh
  have hcard : (Fintype.card S : ℝ) ≤ k * ((2 * (k + 1) + 1) * N) ^ 2 := by
    simp only [S, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hh : 2 * ((k + 1 : ℝ) * N) + 1 ≤ (2 * (k + 1) + 1) * N := by linarith only [hN₁]
    rw [← pow_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by positivity)
  refine (measure_mono hcover).trans ((measure_iUnion_fintype_le P E).trans ?_)
  refine (Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hE p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (k * ((2 * (k + 1) + 1) * N) ^ 2) * (Cp * (N : ℝ) ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = D * (N : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hN₀.le, Real.rpow_neg hN₀.le]
      norm_num [D, Real.rpow_ofNat]
      field_simp
    _ ≤ _ := hsmall.le

end FPPLattice
