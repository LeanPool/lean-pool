/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.LaguerreMass

/-! A uniform relative mass window, derived without assuming an unverified
Laguerre moment recurrence. A looser factor 32 replaces the manuscript's 8. -/

@[expose] public section
noncomputable section
namespace U22P
open U22V.Laguerre MeasureTheory Set
/-- The cutoff `32 * (n + 1)` in the uniform Laguerre packet mass estimate. -/
def window (n : ℕ) : ℝ := 32*((n:ℝ)+1)
theorem packet_measurable {n : ℕ} (c : Fin (n + 1) → ℂ) : Measurable (packet c) := by
  unfold packet
  exact Finset.measurable_fun_sum Finset.univ (fun i _ => (measurable_const (a := c i)).mul
      (ordinary_measurable i))

theorem packetMass_measurable {n : ℕ} (c : Fin (n + 1) → ℂ) : Measurable (packetMass c) :=
  (Real.continuous_exp.measurable.comp measurable_id.neg).mul ((packet_measurable
      c).norm.pow_const 2)

theorem packetMass_integrable {n : ℕ} (c : Fin (n + 1) → ℂ) :
    IntegrableOn (packetMass c) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) 0).const_mul
    (envC n * ∑ i, ‖c i‖^2)
  apply h.mono' (packetMass_measurable c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ packetMass c t by unfold packetMass; positivity)]
  exact packetMass_envelope c ht.le

private theorem numericalWindow (n : ℕ) :
    2*envC n * Real.exp ((-1/2)*window n) ≤ 1/4 := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h128 : (128:ℝ) ≤ Real.exp 16 := by
    have e := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) h2 16
    rw [←Real.exp_natCast_mul] at e
    norm_num at e; linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 128) h128 (n+1)
  have hl : ((n:ℝ)+1) ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  have hcompact : 8*envC n ≤ (128:ℝ)^(n+1) := by
    have h := mul_le_mul_of_nonneg_right hl (show 0 ≤ (64:ℝ)^n by positivity)
    have H : ((8:ℝ)^n)^2 = (64:ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hprod : (2:ℝ)^n*64^n = 128^n := by rw [←mul_pow]; norm_num
    rw [hprod] at h
    unfold envC
    rw [mul_pow,H,pow_succ (128:ℝ) n]
    nlinarith [show 0 ≤ (128:ℝ)^n by positivity]
  have hfin := hcompact.trans hpow
  rw [←Real.exp_natCast_mul] at hfin
  push_cast at hfin
  rw [show (-1/2)*window n = -(((n:ℝ)+1)*16) by unfold window; ring, Real.exp_neg,
      ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem packetMass_window {n : ℕ} (c : Fin (n + 1) → ℂ) :
    (3/4)*(∑ i, ‖c i‖^2) ≤ ∫ t in Ioc 0 (window n), packetMass c t := by
  let L := window n
  let m := ∑ i, ‖c i‖^2
  have hL : 0 ≤ L := by dsimp [L,window]; positivity
  have hi := packetMass_integrable c
  have hi' : IntegrableOn (packetMass c) (Ioi L) := hi.mono_set (fun _ ht => hL.trans_lt ht)
  have upperInt := (integrableOn_exp_mul_Ioi (a := -1/2) (by norm_num) L).const_mul (envC n*m)
  have tail := setIntegral_mono_on hi' upperInt measurableSet_Ioi
    (fun t ht => packetMass_envelope c (hL.trans ht.le))
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num) L] at tail
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => sq_nonneg _
  have small := mul_le_mul_of_nonneg_right (numericalWindow n) hm
  change 2*envC n*Real.exp ((-1/2)*L)*m ≤ _ at small
  have split := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set
      Ioc_subset_Ioi_self) hi'
  rw [Ioc_union_Ioi_eq_Ioi hL,packetMass_total] at split
  change m = _ at split
  change _ ≤ ∫ t in Ioc 0 L, packetMass c t
  change 3/4*m ≤ _
  linarith

end U22P
