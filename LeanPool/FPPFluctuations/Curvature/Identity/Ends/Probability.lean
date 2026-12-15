/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Predicates
import LeanPool.FPPFluctuations.Curvature.Found.Predicates.Probability
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-! Logarithmic cutoffs and polynomial union bounds for layer-end connections. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem ends_one_le_log {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ Real.log ((k : ℝ) ^ 20) := by
  rw [Real.log_pow]
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ k by exact_mod_cast hk)
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Real.log_two_gt_d9]

theorem ends_log_tail_holdsWOP {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i) (k₀ : ℕ)
    {E : ι → Set Ω} {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : 1 < b)
    (htail : ∀ i, k₀ ≤ k i →
      P (E i)ᶜ ≤ ENNReal.ofReal (A * Real.exp (-a * Real.log ((k i : ℝ) ^ 20) ^ b))) :
    HoldsWOP P (fun i => k i ^ 20) E := by
  intro D hD
  have hh : ∀ᶠ n : ℝ in atTop, D / a ≤ n ^ (b - 1) :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).eventually_ge_atTop _
  obtain ⟨H, hH⟩ := eventually_atTop.mp hh
  have hlog : Tendsto (fun j : ℕ => Real.log ((j : ℝ) ^ 20)) atTop atTop := by
    have hpow : Tendsto (fun x : ℝ => x ^ (20 : ℕ)) atTop atTop := by
      have ht := tendsto_rpow_atTop (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)
      simpa only [Real.rpow_natCast] using ht
    exact Real.tendsto_log_atTop.comp (hpow.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop H)
  let J := max (max K k₀) 2
  let B := max A (((J : ℝ) ^ 20) ^ D)
  refine ⟨B, hA.trans_le (le_max_left _ _), fun i => ?_⟩
  let n : ℝ := (k i : ℝ) ^ 20
  have hkpos : 0 < k i := by have := hk i; omega
  have hn : 0 < n := by
    dsimp [n]
    exact pow_pos (by exact_mod_cast hkpos) 20
  change P (E i)ᶜ ≤ ENNReal.ofReal (B * ((↑(k i ^ 20) : ℝ) ^ (-D)))
  rw [Nat.cast_pow]
  change P (E i)ᶜ ≤ ENNReal.ofReal (B * n ^ (-D))
  by_cases hJ : J ≤ k i
  · have hl := ends_one_le_log (hk i)
    have hlarge := hH _ (hK _ ((le_max_left K k₀).trans (le_max_left _ _) |>.trans hJ))
    have hcomp : D * Real.log n ≤ a * Real.log n ^ b := by
      have hh₁ := (div_le_iff₀ ha).mp hlarge
      have he : b = (b - 1) + 1 := by ring
      rw [he, Real.rpow_add (zero_lt_one.trans_le hl), Real.rpow_one]
      rw [← mul_assoc, mul_comm a]
      exact mul_le_mul_of_nonneg_right hh₁ (by linarith)
    refine (htail i ((le_max_right K k₀).trans (le_max_left _ _) |>.trans hJ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_def_of_pos hn]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      (hA.le.trans (le_max_left _ _))
  · have hs : n ≤ (J : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (le_of_not_ge hJ)) 20
    have hB : n ^ D ≤ B := (Real.rpow_le_rpow hn.le hs hD.le).trans (le_max_right _ _)
    have hOne : 1 ≤ B * n ^ (-D) := by
      rw [← inv_mul_cancel₀ (Real.rpow_pos_of_pos hn D).ne', Real.rpow_neg hn.le]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hB
        (inv_nonneg.mpr (Real.rpow_nonneg hn.le D))
    calc
      P (E i)ᶜ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hOne

/-- Cut indices and vertices in the finite window used for the end-pair estimates. -/
@[expose] noncomputable def endsWindow (n : ℕ) : Finset (ℤ × Vertex 1) :=
  let I := Finset.Icc (-(2 * (n : ℤ) ^ 4)) (2 * (n : ℤ) ^ 4)
  (I ×ˢ (I ×ˢ I)).image (fun (i, x, y) => (i, vtx x y))

theorem ends_mem_window {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {i : ℤ} {v : Vertex 1}
    (hx : |(v.1 : ℝ)| ≤ (n : ℝ) ^ 4) (hy : |(v.2 0 : ℝ)| ≤ (n : ℝ) ^ 4)
    (hlo : i * (L : ℤ) ≤ v.1) (hhi : v.1 ≤ (i + 1) * (L : ℤ)) :
    (i, v) ∈ endsWindow n := by
  classical
  have hn' : 1 ≤ (n : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hn)
  have hx' : |v.1| ≤ (n : ℤ) ^ 4 := by exact_mod_cast hx
  have hy' : |v.2 0| ≤ (n : ℤ) ^ 4 := by exact_mod_cast hy
  have hL' : 1 ≤ (L : ℤ) := by exact_mod_cast hL
  have hi : |i| ≤ 2 * (n : ℤ) ^ 4 := by
    rw [abs_le]
    constructor
    · by_cases h : 0 ≤ i + 1
      · omega
      · have hb := mul_nonpos_of_nonpos_of_nonneg (show i + 1 ≤ 0 by omega) (sub_nonneg.mpr hL')
        nlinarith only [hb, hhi, (abs_le.mp hx').1, hn']
    · by_cases h : 0 ≤ i
      · have hb := mul_nonneg h (sub_nonneg.mpr hL')
        nlinarith only [hb, hlo, (abs_le.mp hx').2, hn']
      · omega
  unfold endsWindow
  refine Finset.mem_image.mpr ⟨(i, v.1, v.2 0), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le]
    exact ⟨hi, hx'.trans (by omega), hy'.trans (by omega)⟩
  · change (i, vtx v.1 (v.2 0)) = (i, v)
    congr 1
    refine Prod.ext (by rfl) ?_
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    rfl

theorem ends_holdsWOP_window {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {len : ι → ℕ} (hlen : ∀ i, 1 ≤ len i) {E : ι × (ℤ × Vertex 1) → Set Ω}
    (h : HoldsWOP P (fun i => len i.1) E) :
    HoldsWOP P len (fun i => ⋂ j ∈ endsWindow (len i), E (i, j)) := by
  classical
  let S (i : ι) := (endsWindow (len i)).image (fun j => (i, j))
  refine (h.biInter_finset S 12 125 ?_ ?_ hlen).mono ?_
  · intro i
    let n := len i
    have hcard : (endsWindow n).card ≤ (4 * n ^ 4 + 1) ^ 3 := by
      unfold endsWindow
      apply Finset.card_image_le.trans
      simp only [Finset.card_product, Int.card_Icc]
      have hI : (2 * (n : ℤ) ^ 4 + 1 - -(2 * (n : ℤ) ^ 4)).toNat = 4 * n ^ 4 + 1 := by
        have hI' : (2 * (n : ℤ) ^ 4 + 1 - -(2 * (n : ℤ) ^ 4)) =
            ((4 * n ^ 4 + 1 : ℕ) : ℤ) := by push_cast; ring
        simp only [hI', Int.toNat_natCast]
      rw [hI]
      exact le_of_eq (by ring)
    have hnR : 1 ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hlen i)
    have hcalc : ((4 * n ^ 4 + 1 : ℕ) : ℝ) ^ 3 ≤ 125 * (n : ℝ) ^ (12 : ℝ) := by
      rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.rpow_natCast]
      push_cast
      calc
        _ ≤ (5 * (n : ℝ) ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = _ := by ring
    have hh : ((S i).card : ℝ) ≤ ((4 * n ^ 4 + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast ((Finset.card_image_le (s := endsWindow n)).trans hcard)
    exact hh.trans hcalc
  · rintro i _ hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    rfl
  · intro i ω hω
    simp only [Set.mem_iInter] at hω ⊢
    intro j hj
    exact hω (i, j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

end FPPCurvature
