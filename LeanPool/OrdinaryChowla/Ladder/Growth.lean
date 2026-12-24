/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Chain

/-! # Simultaneous control of the initial and final scales -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder

theorem R_tendsto : Tendsto R atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem height_tendsto : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [R_tendsto.eventually_ge_atTop (b : ℝ), R_tendsto.eventually_ge_atTop 1]
    with X hx hx'
  have hh : (b : ℝ) ≤ (height X : ℝ) :=
    hx.trans ((le_self_pow₀ hx' (by decide : 12 ≠ 0)).trans (Nat.le_ceil _))
  exact_mod_cast hh

theorem height_upper {X : ℝ} (hX : 1 ≤ R X) : (height X : ℝ) ≤ 2 * (R X) ^ 12 := by
  have hu := Nat.ceil_lt_add_one (show 0 ≤ (R X) ^ 12 by positivity)
  unfold height
  linarith [one_le_pow₀ hX (n := 12)]

theorem base_eventually : ∀ᶠ X : ℝ in atTop, Base X (height X) := by
  have h₁ := (Real.tendsto_exp_div_pow_atTop 12).comp R_tendsto
  have h₂ := R_tendsto.eventually (fence_exp (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ), R_tendsto.eventually_ge_atTop 1,
    h₁.eventually_ge_atTop 128, h₂] with X hx hr hh hf
  have hb := height_upper hr
  have hpos : 0 < R X := by linarith
  change 128 ≤ Real.exp (R X) / (R X) ^ 12 at hh
  rw [le_div_iff₀ (by positivity)] at hh
  have he : Real.exp (R X) = Real.log X := Real.exp_log (Real.log_pos hx)
  refine ⟨hx, hpos, hb, ?_, ?_, ?_⟩
  · linarith [Real.log_le_self (by linarith : 0 ≤ X)]
  · linarith [Nat.cast_nonneg (α := ℝ) (height X)]
  · linarith [hf _ hb]

theorem final_z {X c : ℝ} {H : ℕ} (hc : c ≤ 1) (hh : H ≤ height X)
    (hbase : Base X (height X)) (h₁ : 1 ≤ triple H)
    (h₂ : 0 < Real.log (Real.log (H : ℝ))) (h₃ : 0 < Real.log (H : ℝ)) (hH : 0 < H) :
    z (threshold c H) ≤ R X := by
  rw [threshold_z c (by linarith)]
  have ht : (triple H) ^ c ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ hc
  refine ht.trans ?_
  have h₄ : Real.log (Real.log (H : ℝ)) ≤ Real.log (H : ℝ) := Real.log_le_self h₃.le
  have hh' : (H : ℝ) ≤ height X := by exact_mod_cast hh
  have hd : Real.log (H : ℝ) ≤ Real.log (height X : ℝ) :=
    Real.log_le_log (by positivity) hh'
  unfold triple
  apply le_trans (Real.log_le_self h₂.le)
  apply le_trans _ (show Real.log (height X : ℝ) ≤ R X from ?_)
  · exact h₄.trans hd
  · have htop : 0 < (height X : ℝ) := by exact_mod_cast hH.trans_le hh
    exact Real.log_le_log htop hbase.log_size

/-- The cutoff can be chosen once, before the input length and the
number of steps are known. -/
structure Tail (c b C : ℝ) (J M : ℕ) : Prop where
  pos : 1 ≤ M
  exponent : c ≤ 1
  powers : ∀ q ≥ M, 4 * q ^ 30 ≤ 2 ^ q
  usable : ∀ H ≥ M, Usable c H
  small : ∀ H ≥ M, threshold c H ≤ b / 12
  constants : ∀ H ≥ M, (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / threshold c H
  cost : ∀ H ≥ M, 384 * C ≤ 1 / threshold c H
  logs : ∀ H ≥ M, 1 ≤ triple H ∧ 0 < Real.log (Real.log (H : ℝ)) ∧ 0 < Real.log (H : ℝ)

theorem tail_exists {c b C : ℝ} (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (J N : ℕ) : ∃ M ≥ N, Tail c b C J M := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := (threshold_tendsto hc).eventually (gt_mem_nhds (by positivity : 0 < b / 12))
  have ht := (tendsto_rpow_atTop (by positivity : 0 < c / 100)).comp triple_tendsto
  have h1 : ∀ᶠ H : ℕ in atTop, 1 / threshold c H = (triple H) ^ (c / 100) := by
    filter_upwards [triple_tendsto.eventually_gt_atTop 0] with H h
    rw [threshold, Real.rpow_neg h.le, one_div, inv_inv]
  have hinv : Tendsto (fun H => 1 / threshold c H) atTop atTop :=
    ht.congr' (h1.mono fun _ h => h.symm)
  have hh : ∀ᶠ H : ℕ in atTop, 1 ≤ H ∧ 4 * H ^ 30 ≤ 2 ^ H ∧ Usable c H ∧
      threshold c H ≤ b / 12 ∧ (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / threshold c H ∧
      384 * C ≤ 1 / threshold c H ∧ 1 ≤ triple H ∧ 0 < Real.log (Real.log (H : ℝ)) ∧
      0 < Real.log (H : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, large_log_power, usable_eventually hc hc', hsmall,
      hinv.eventually_ge_atTop ((100000 * (J : ℝ) ^ 3) ^ 2), hinv.eventually_ge_atTop (384 * C),
      triple_tendsto.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp hlog).eventually_gt_atTop
        0,
      hlog.eventually_gt_atTop 0] with H h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁, h₂, h₃, h₄.le, h₅, h₆, h₇, h₈, h₉⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop N))
  have h (H : ℕ) (hH : M ≤ H) := (hM H hH).1
  exact ⟨M, (hM M le_rfl).2, (h M le_rfl).1, hc'.le, fun q hq => (h q hq).2.1,
    fun H hH => (h H hH).2.2.1, fun H hH => (h H hH).2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.1, fun H hH => (h H hH).2.2.2.2.2.1,
    fun H hH => (h H hH).2.2.2.2.2.2⟩

end Chowla.Ladder
