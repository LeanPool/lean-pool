/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Fintype.Order

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A finite maximum with a uniform exceptional tail and a polynomial second moment. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace FPPCurvature

theorem join_rpow_add_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  rcases le_total x y with h | h
  · have hh : x + y ≤ 2 * y := by linarith
    calc
      _ ≤ (2 * y) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) hh hr
      _ = 2 ^ r * y ^ r := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hx _)) (by
        positivity)
  · have hh : x + y ≤ 2 * x := by linarith
    calc
      _ ≤ (2 * x) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) hh hr
      _ = 2 ^ r * x ^ r := Real.mul_rpow (by norm_num) hx
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hy _)) (by
        positivity)

theorem join_integral_max_of_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {B d r K C c θ : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ n₀ : ℝ, ∀ n : ℝ, max 1 n₀ ≤ n → ∀ A : ℝ, 0 ≤ A →
      ∀ (g : ℤ → Ω → ℝ), (∀ y, Measurable (g y)) → (∀ y ω, 0 ≤ g y ω) →
      (∀ y, Integrable (fun ω => g y ω ^ (2 * r)) P ∧
        ∫ ω, g y ω ^ (2 * r) ∂P ≤ K * n ^ d) →
      (∀ y, P {ω | A < g y ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * n ^ θ)))) →
      let Y := ⌊n ^ B⌋
      Integrable (fun ω => (⨆ y : Finset.Icc (-Y) Y, g y ω) ^ r) P ∧
      ∫ ω, (⨆ y : Finset.Icc (-Y) Y, g y ω) ^ r ∂P ≤ A ^ r + 3 * K + 1 := by
  classical
  let s := B + d
  let p := (B + s) / θ
  have hp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp (tendsto_rpow_atTop hθ)
  have he := hp.const_mul (3 * C)
  rw [mul_zero] at he
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨n₀, fun n hn A hA g hg hg₀ hm ht => ?_⟩
  have hn₁ := (le_max_left 1 n₀).trans hn
  have hnp := zero_lt_one.trans_le hn₁
  let Y := ⌊n ^ B⌋
  let I := Finset.Icc (-Y) Y
  have hY : 0 ≤ Y := Int.floor_nonneg.mpr (by positivity)
  let : Nonempty I := ⟨⟨0, Finset.mem_Icc.mpr ⟨by omega, hY⟩⟩⟩
  have hcard : (I.card : ℝ) ≤ 3 * n ^ B := by
    have hh := Int.card_Icc_of_le (a := -Y) (b := Y) (by omega)
    have hcard' : (I.card : ℝ) = 2 * (Y : ℝ) + 1 := by
      change ((Finset.Icc (-Y) Y).card : ℝ) = _
      exact_mod_cast (show ((Finset.Icc (-Y) Y).card : ℤ) = 2 * Y + 1 by omega)
    rw [hcard']
    linarith only [Int.floor_le (n ^ B), Real.one_le_rpow hn₁ hB.le]
  let S (y : ℤ) := {ω | A < g y ω}
  have hS (y : ℤ) : MeasurableSet (S y) := measurableSet_lt measurable_const (hg y)
  let f (y : ℤ) (ω : Ω) := n ^ (-s) * g y ω ^ (2 * r) +
    (S y).indicator (fun _ => n ^ s) ω
  have hf (y : ℤ) : Integrable (f y) P :=
    ((hm y).1.const_mul _).add ((integrable_const _).indicator (hS y))
  have hf₀ (y : ℤ) (ω : Ω) : 0 ≤ f y ω := add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (hg₀ y ω) _))
    (indicator_nonneg (fun _ _ => Real.rpow_nonneg hnp.le s : ∀ z ∈ S y, 0 ≤ (fun _ : Ω =>
      n ^ s) z) ω)
  have hfg (y : ℤ) (ω : Ω) : g y ω ^ r ≤ A ^ r + f y ω := by
    by_cases h : ω ∈ S y
    · have hsq : g y ω ^ (2 * r) = (g y ω ^ r) ^ 2 := by
        rw [← Real.rpow_natCast (g y ω ^ r) 2, ← Real.rpow_mul (hg₀ y ω)]
        congr 1
        push_cast
        ring
      dsimp only [f]
      rw [indicator_of_mem h, hsq]
      rcases le_total (g y ω ^ r) (n ^ s) with hle | hle
      · linarith only [hle, Real.rpow_nonneg hA r,
          mul_nonneg (Real.rpow_nonneg hnp.le (-s)) (sq_nonneg (g y ω ^ r))]
      · have hh := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (hg₀ y ω) r)
        have hpp := Real.rpow_pos_of_pos hnp s
        rw [Real.rpow_neg hnp.le, inv_mul_eq_div]
        have hl : g y ω ^ r ≤ (g y ω ^ r) ^ 2 / n ^ s :=
          (le_div_iff₀ hpp).mpr (by nlinarith only [hh])
        linarith only [hl, Real.rpow_nonneg hA r, hpp.le]
    · exact (Real.rpow_le_rpow (hg₀ y ω) (le_of_not_gt h) hr.le).trans (le_add_of_nonneg_right (hf₀
      y ω))
  let G (ω : Ω) := (⨆ y : I, g y ω) ^ r
  let R (ω : Ω) := A ^ r + ∑ y ∈ I, f y ω
  have hR : Integrable R P := (integrable_const _).add (integrable_finsetSum _ fun y _ => hf y)
  have hG₀ (ω : Ω) : 0 ≤ G ω := Real.rpow_nonneg
    ((hg₀ (0 : ℤ) ω).trans (le_ciSup (Finite.bddAbove_range fun y : I => g y ω)
      (⟨0, Finset.mem_Icc.mpr ⟨by omega, hY⟩⟩ : I))) _
  have hGR (ω : Ω) : G ω ≤ R ω := by
    obtain ⟨y, hy, hm⟩ := I.exists_max_image (fun y => g y ω) ⟨0, Finset.mem_Icc.mpr ⟨by omega, hY⟩⟩
    have hsup : (⨆ z : I, g z ω) = g y ω :=
      le_antisymm (ciSup_le fun z => hm z z.property) (le_ciSup (Finite.bddAbove_range fun z : I =>
        g z ω) (⟨y, hy⟩ : I))
    dsimp only [G, R]
    rw [hsup]
    exact (hfg y ω).trans (add_le_add le_rfl (Finset.single_le_sum (fun z _ => hf₀ z ω) hy))
  have hGi : Integrable G P := hR.mono'
    ((Measurable.iSup fun y : I => hg y).pow_const r).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hG₀ ω)]; exact hGR ω)
  refine ⟨hGi, (integral_mono hGi hR hGR).trans ?_⟩
  have hfmean (y : ℤ) : ∫ ω, f y ω ∂P ≤
      n ^ (-s) * (K * n ^ d) + n ^ s * (C * Real.exp (-(c * n ^ θ))) := by
    dsimp only [f]
    rw [integral_add ((hm y).1.const_mul _) ((integrable_const _).indicator (hS y)),
      integral_const_mul,
      integral_indicator_const _ (hS y), smul_eq_mul, measureReal_def, mul_comm (P (S y)).toReal]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm y).2 (by positivity))
      (mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht y)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))) (by positivity))
  dsimp only [R]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun y _ => hf y),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun y _ => hf y)]
  have hsuma := Finset.sum_le_sum (fun y (_ : y ∈ I) => hfmean y)
  rw [Finset.sum_const, nsmul_eq_mul] at hsuma
  have hmass := (mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ n ^ (-s) * (K * n ^ d) + n ^ s * (C * Real.exp (-(c * n ^ θ))) by positivity))
  have hfirst : 3 * n ^ B * (n ^ (-s) * (K * n ^ d)) = 3 * K := by
    calc
      _ = 3 * K * ((n ^ B * n ^ (-s)) * n ^ d) := by ring
      _ = _ := by
        have hexponent : B + -s + d = 0 := by
          dsimp [s]
          ring
        rw [← Real.rpow_add hnp, ← Real.rpow_add hnp, hexponent, Real.rpow_zero, mul_one]
  have hsecond : 3 * n ^ B * (n ^ s * (C * Real.exp (-(c * n ^ θ)))) < 1 := by
    calc
      _ = 3 * C * ((n ^ θ) ^ p * Real.exp (-c * n ^ θ)) := by
        rw [← Real.rpow_mul hnp.le, show θ * p = B + s by dsimp [p]; field_simp,
          Real.rpow_add hnp B s, neg_mul]
        ring1
      _ < 1 := hn₀ n ((le_max_right 1 _).trans hn)
  conv at hmass => rhs; rw [mul_add, hfirst]
  linarith only [hsuma, hmass, hsecond]

end FPPCurvature
