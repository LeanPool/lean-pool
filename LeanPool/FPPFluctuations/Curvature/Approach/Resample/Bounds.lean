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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import LeanPool.FPPFluctuations.Curvature.Approach.Resample.Combine
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Probability estimates for one fine site and for the union over fine sites. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal BigOperators

namespace FPPCurvature

open CurvatureVariance

open Classical in
theorem resample_local_bad_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (R : Finset ℕ) (H : ℕ → Set (Edge 1)) (G : ℕ → Set (Config 1))
    (Old Test Reg : ℕ → Config 1 → Prop) (End : Set (Config 1))
    (hGM : ∀ j ∈ R, MeasurableSet (G j)) (hEndM : MeasurableSet End)
    (hgood : ∀ j ∈ R, ∀ ω ∈ End, Test j ω → Old j ω ∧ ω ∈ G j)
    (hreg : ∀ j ω, Old j ω → ω ∈ G j →
      ENNReal.ofReal (9 / 10) ≤ condOutside (fun _ : Edge 1 => F) (H j) (G j) ω → Reg j ω)
    (n : ℕ) (hn₁ : (1 : ℝ) ≤ n) (hRcard : (R.card : ℝ) ≤ 2 * n)
    (δ Ce Cf : ℝ) (hδ : 0 < δ) (hCe : 0 < Ce) (hCf : 0 < Cf)
    (hEndB : (Measure.infinitePi fun _ : Edge 1 => F) Endᶜ ≤
      ENNReal.ofReal (Ce * (n : ℝ) ^ (-36 : ℝ)))
    (hFreq' : ∀ H' : ℕ → Set (Edge 1),
      let P₀ := Measure.infinitePi fun _ : Edge 1 => F
      P₀.prod P₀ {q | (δ / 40) * (R.card : ℝ) <
        ((R.filter fun j => ¬ Test j (refill (H' j) q.1 q.2)).card : ℝ)} ≤
        ENNReal.ofReal (Cf * (n : ℝ) ^ (-35 : ℝ))) :
    let d := δ / 40
    let Cs := (Ce + Cf) + d⁻¹ * (Cf + 2 * Ce)
    (Measure.infinitePi fun _ : Edge 1 => F) {ω | δ * (R.card : ℝ) <
      ((R.filter fun j => ¬ Reg j ω).card : ℝ)} ≤ ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ)) := by
  dsimp only
  let d := δ / 40
  let Cs := (Ce + Cf) + d⁻¹ * (Cf + 2 * Ce)
  let P₀ := Measure.infinitePi fun _ : Edge 1 => F
  have hd : 0 < d := by dsimp [d]; positivity
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hOldB :
      P₀ {ω | d * (R.card : ℝ) < ((R.filter fun j => ¬ Test j ω).card : ℝ)} ≤
        ENNReal.ofReal (Cf * (n : ℝ) ^ (-35 : ℝ)) := by
    have hh := hFreq' (fun _ => ∅)
    have hEmpty (q : Config 1 × Config 1) : refill ∅ q.1 q.2 = q.1 := by
      funext e
      exact refill_apply_of_notMem _ _ (by simp : e ∉ (∅ : Set (Edge 1)))
    simp_rw [hEmpty] at hh
    rwa [show {q : Config 1 × Config 1 | d * (R.card : ℝ) <
        ((R.filter fun j => ¬ Test j q.1).card : ℝ)} =
        {ω : Config 1 | d * (R.card : ℝ) < ((R.filter fun j => ¬ Test j ω).card : ℝ)} ×ˢ Set.univ by
      ext q
      simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true], Measure.prod_prod, measure_univ,
        mul_one] at hh
  have hResample := resample_measure_failures_le (fun _ : Edge 1 => F) R H G Old Test End
    hGM hEndM hgood hδ hEndB hOldB (hFreq' H)
  refine (measure_mono ?_).trans (hResample.trans ?_)
  · intro ω hω
    change δ * (R.card : ℝ) < ((R.filter fun j => ¬ Reg j ω).card : ℝ) at hω
    change δ * (R.card : ℝ) < ((R.filter fun j => ¬ (Old j ω ∧ ω ∈ G j ∧
      ENNReal.ofReal (9 / 10) ≤ condOutside (fun _ : Edge 1 => F) (H j) (G j) ω)).card : ℝ)
    refine hω.trans_le (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro j hj
    obtain ⟨hjR, hjbad⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjR, fun ⟨hO, hG, hcond⟩ => hjbad ?_⟩
    exact hreg j ω hO hG hcond
  · let e := Ce * (n : ℝ) ^ (-36 : ℝ)
    let f := Cf * (n : ℝ) ^ (-35 : ℝ)
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hRe : 0 ≤ (R.card : ℝ) * e := by positivity
    change (ENNReal.ofReal e + ENNReal.ofReal f) +
      (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal f + (R.card : ℝ≥0∞) * ENNReal.ofReal e) ≤
      ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ))
    rw [← ENNReal.ofReal_inv_of_pos hd, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hf hRe,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), ← ENNReal.ofReal_add he hf,
      ← ENNReal.ofReal_add (add_nonneg he hf) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow₀ : (n : ℝ) ^ (-36 : ℝ) ≤ (n : ℝ) ^ (-35 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
    have hmul : (R.card : ℝ) * (Ce * (n : ℝ) ^ (-36 : ℝ)) ≤ 2 * Ce * (n : ℝ) ^ (-35 : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hRcard (by positivity)).trans_eq ?_
      calc
        _ = 2 * Ce * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-36 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hnpos]; norm_num
    calc
      _ ≤ (Ce * (n : ℝ) ^ (-35 : ℝ) + f) +
          d⁻¹ * (f + 2 * Ce * (n : ℝ) ^ (-35 : ℝ)) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hpow₀ hCe.le) _)
          (mul_le_mul_of_nonneg_left (add_le_add_right hmul _) (inv_nonneg.mpr hd.le))
      _ = _ := by dsimp only [f, Cs]; ring

theorem resample_cylinder_end_box {n T D K r W x y : ℝ}
    (hn : 2 ≤ n) (hT : 0 ≤ T) (hD : 0 ≤ D) (hK : 0 < K) (hr : 0 ≤ r)
    (hrn : r ≤ n) (hW : W ≤ K * n)
    (hbig : 3 + (T + 1) + (5 / 4 * (T + 1) + (D + 1) * K) ≤ n)
    {t : ℝ} (ht : |t| ≤ 5 / 4)
    (hx : |x| ≤ (T + 1 / 2) * r)
    (hy : |y| ≤ n ^ 3 + |t| * ((T + 1 / 2) * r) + (D + 1) * W) :
    |x| ≤ n ^ 4 ∧ |y| ≤ n ^ 4 := by
  have hnpos : 0 ≤ n := by linarith
  have h₀ : 0 ≤ 5 / 4 * (T + 1) + (D + 1) * K := by positivity
  have htime : (T + 1 / 2) * r ≤ (T + 1) * n :=
    mul_le_mul (by linarith) hrn hr (by positivity)
  have hsq : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨hx.trans (htime.trans ((?_ : (T + 1) * n ≤ n ^ 2).trans hsq)), hy.trans ?_⟩
  · have hh : T + 1 ≤ n := by linarith only [hbig, h₀]
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hh hnpos
  · have hh₁ := mul_le_mul ht htime (mul_nonneg (by positivity) hr) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    have hh₂ := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ D + 1)
    have hh₃ : 5 / 4 * (T + 1) + (D + 1) * K ≤ n := by linarith only [hbig, hT]
    have hh₄ : n ^ 3 + n ^ 2 ≤ n ^ 4 := by
      have ha := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
      have hb := mul_le_mul_of_nonneg_right hn (pow_nonneg hnpos 3)
      nlinarith only [ha, hb, sq_nonneg n]
    nlinarith only [hh₁, hh₂, hh₄, mul_le_mul_of_nonneg_right hh₃ hnpos]

open Classical in
theorem resample_union_sites_le {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Zs : Finset J) (Bad : J → Set Ω) (n : ℕ) (Cs : ℝ)
    (hn₁ : (1 : ℝ) ≤ n) (hCs : 0 < Cs)
    (hsites : (Zs.card : ℝ) ≤ 12 * (n : ℝ) ^ (5 : ℕ))
    (hsite : ∀ ij ∈ Zs, P (Bad ij) ≤ ENNReal.ofReal (Cs * (n : ℝ) ^ (-35 : ℝ))) :
    P (⋃ ij ∈ Zs, Bad ij) ≤ ENNReal.ofReal (12 * Cs * (n : ℝ) ^ (-20 : ℝ)) := by
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hu := (measure_biUnion_finset_le Zs Bad).trans (Finset.sum_le_sum hsite)
  refine hu.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
    positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (12 * (n : ℝ) ^ (5 : ℕ)) * (Cs * (n : ℝ) ^ (-35 : ℝ)) :=
      mul_le_mul_of_nonneg_right hsites (by positivity)
    _ = 12 * Cs * (n : ℝ) ^ (-30 : ℝ) := by
      rw [← Real.rpow_natCast]
      calc
        _ = 12 * Cs * ((n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-35 : ℝ)) := by norm_num; ring
        _ = _ := by rw [← Real.rpow_add hnpos]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by
      positivity)

end FPPCurvature
