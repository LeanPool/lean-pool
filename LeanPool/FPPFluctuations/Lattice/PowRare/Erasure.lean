/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowRare.Decay
public import LeanPool.FPPFluctuations.Lattice.PowCopy.Defs
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Axis

/-! The axis-chart offer conversion and absorption of the erasure majorant. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

theorem powRare_orderedOffers {μ : PtNorm 1} {κ : ℝ} {S T : Finset ℤ}
    {G H f : ℤ → ℝ} (h : PowOrderedOffers μ κ S T G H f) :
    S.Nonempty ∧ T.Nonempty ∧ corOrderedOffers S T G H (corVertical μ 0 - κ) ∧
      ∀ x y : ℤ, |f x - f y| ≤ (corVertical μ 0 - κ) * |(x : ℝ) - y| := by
  rw [cor_contact_zero_vertical]
  rcases h with ⟨hf, ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, hm, hG, hH⟩⟩
  · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _,
      Or.inr ⟨i, j, hij, rfl, rfl⟩, hf⟩
  · have hn : (Finset.Icc i j).Nonempty := ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
    exact ⟨hn, hn, Or.inl ⟨i, j, hij, rfl, rfl, hG, hH, hm⟩, hf⟩

theorem powRare_eventually_erasure_bound {a b d D M C : ℝ}
    (hba : b < a) (hd : 0 < d) (hD : 0 < D) (hM : 1 ≤ M)
    (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ mass : ℝ≥0∞,
      mass ≤ ENNReal.ofReal (M * Real.exp (M * (M * (n : ℝ)) / Real.log (n : ℝ) ^ a)) →
      (n : ℝ≥0∞) * (ENNReal.ofReal C *
        ENNReal.ofReal (D * Real.exp (-(d * powRareRate b n))) *
          ((n : ℝ≥0∞) ^ 3 + mass)) ≤
        ENNReal.ofReal (C * D * (1 + M) * Real.exp (-(d / 2 * powRareRate b n))) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have htend := (tendsto_rpow_atTop (sub_pos.mpr hba)).comp (Real.tendsto_log_atTop.comp hn)
  filter_upwards [htend.eventually_ge_atTop (M * M / (d / 4)),
    hn.eventually (powRare_eventually_poly_le_exp b (d / 4) 4 (by positivity)),
    eventually_ge_atTop (2 : ℕ)] with n hm hpoly hn₂ mass hmass
  let r : ℝ := n
  let t := d / 4 * powRareRate b r
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast (show 1 ≤ n by omega)
  have ht : 0 ≤ t := mul_nonneg (by positivity)
    (powRareRate_nonneg _ (by dsimp [r]; exact_mod_cast (show 1 < n by omega)))
  have hp : r ^ (4 : ℕ) ≤ Real.exp t := by
    change (n : ℝ) ^ (4 : ℝ) ≤ Real.exp t at hpoly
    simpa only [← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_natCast] using hpoly
  change M * M / (d / 4) ≤ Real.log r ^ (a - b) at hm
  have hlog := Real.log_pos (show 1 < r by dsimp [r]; exact_mod_cast (show 1 < n by omega))
  have hm' : M * (M * r) / Real.log r ^ a ≤ t := by
    have hc := (div_le_iff₀ (show 0 < d / 4 by positivity)).mp hm
    rw [show a = (a - b) + b by ring, Real.rpow_add hlog, div_mul_eq_div_div]
    dsimp [t, powRareRate]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hlog.le _)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ r by linarith)]
  have hmass' : mass ≤ ENNReal.ofReal (M * Real.exp t) :=
    hmass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hm') (by linarith)))
  have hc : 0 ≤ C := by linarith
  have hbound :
      (n : ℝ≥0∞) * (ENNReal.ofReal C * ENNReal.ofReal (D * Real.exp (-(d * powRareRate b n))) *
        ((n : ℝ≥0∞) ^ 3 + mass)) ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal C * ENNReal.ofReal (D * Real.exp (-(d * powRareRate b n))) *
        ((n : ℝ≥0∞) ^ 3 + ENNReal.ofReal (M * Real.exp t))) := by
    gcongr
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change r * (C * (D * Real.exp (-(d * powRareRate b r))) *
    (r ^ 3 + M * Real.exp t)) ≤ _
  have hr' : r ≤ Real.exp t :=
    (le_self_pow₀ hr (by decide : (4 : ℕ) ≠ 0)).trans hp
  have hs : r * (r ^ 3 + M * Real.exp t) ≤ (1 + M) * Real.exp (2 * t) := by
    rw [mul_add, ← pow_succ' r 3, add_mul, one_mul, two_mul, Real.exp_add]
    apply add_le_add
    · exact hp.trans (le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp ht))
    · rw [mul_left_comm r M]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' (Real.exp_nonneg _))
        (by linarith)
  calc
    _ = (C * (D * Real.exp (-(d * powRareRate b r)))) * (r * (r ^ 3 + M * Real.exp t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [show -(d / 2 * powRareRate b r) = -(d * powRareRate b r) + 2 * t by dsimp [t]; ring,
        Real.exp_add]
      ring

end FPPLattice
