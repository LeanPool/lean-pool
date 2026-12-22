/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Lower
public import LeanPool.PlanarHalvingLines.KEdges

/-! # The exponent of the extremal halving-line count -/

@[expose] public section

namespace Halving

open Filter Topology Finset

private theorem h_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (h n : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  classical
  obtain ⟨C, hC, hE⟩ := kEdges_upper ε hε
  refine ⟨C, hC, fun n => ?_⟩
  have hu : h n ≤ ⌊C * (n : ℝ) ^ (1 + ε)⌋₊ := by
    apply csSup_le'
    rintro m ⟨S, hS, hgp, rfl⟩
    by_cases hz : (halvingLines S).card = 0
    · rw [hz]
      exact Nat.zero_le _
    obtain ⟨T, hT⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨p, q, -, _, _, _, hp, _⟩ := (mem_filter.mp hT).2
    let k := n / 2 - 1
    have hkn : 2 * (k + 1) ≤ S.card := by unfold k; omega
    have hsub : halvingLines S ⊆ kEdges S k := by
      intro U hU
      obtain ⟨hu, a, b, hab, ha, hb, hne, hcount, _⟩ := mem_filter.mp hU
      exact mem_filter.mpr ⟨hu, a, b, hab, ha, hb, hne, Or.inl (by unfold k; omega)⟩
    apply Nat.le_floor
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hE S hgp k hkn).trans ?_)
    rw [hS, Real.rpow_add (by exact_mod_cast (by omega : 0 < n) : 0 < (n : ℝ)), Real.rpow_one,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (by omega : k + 1 ≤ n)) hε.le) (by positivity)
  exact (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))

theorem h_littleO (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => (h n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + ε)) := by
  have hp : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hb⟩ := h_bound _ hp
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have ht := (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hc hC)), eventually_ge_atTop 1] with n hnc hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall : C * (n : ℝ) ^ (-(ε / 2)) < c :=
    (lt_div_iff₀' hC).mp hnc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)]
  refine (hb n).trans ?_
  rw [show 1 + ε / 2 = -(ε / 2) + (1 + ε) by ring, Real.rpow_add hn0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.rpow_nonneg hn0.le _)

theorem h_upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (h n : ℝ) ≤ (n : ℝ) ^ (1 + δ) := by
  refine eventually_atTop.mp ?_
  filter_upwards [(h_littleO δ hδ).bound one_pos] with n hn
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (h n) : (0 : ℝ) ≤ _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hn

theorem h_exponent :
    Tendsto (fun k : ℕ => Real.log (h (2 * k)) / Real.log (2 * k)) atTop (𝓝 1) := by
  have hlow : ∀ k : ℕ, k ≤ h (2 * k) := by
    intro k
    have := h_lower (2 * k) (even_two_mul k)
    simpa using this
  have hg : Tendsto (fun k : ℕ => Real.log k / Real.log (2 * k)) atTop (𝓝 1) := by
    have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlog2 : Tendsto (fun k : ℕ => Real.log 2 + Real.log k) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hlog
    have h0 : Tendsto (fun k : ℕ => Real.log 2 / (Real.log 2 + Real.log k)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hlog2
    have h1 : Tendsto (fun k : ℕ => 1 - Real.log 2 / (Real.log 2 + Real.log k)) atTop
        (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hlk : 0 < Real.log k + Real.log 2 := by
      have : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) hk0.ne']
    have : Real.log 2 + Real.log k ≠ 0 := by linarith
    field_simp
    ring
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [hg.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with k hk hk1
    refine hk.trans_le ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hpos : 0 < Real.log (2 * (k : ℝ)) := by
      apply Real.log_pos
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    apply div_le_div_of_nonneg_right _ hpos.le
    apply Real.log_le_log hk0
    exact_mod_cast hlow k
  · obtain ⟨N₀, hN₀⟩ := h_upper ((b - 1) / 2) (by linarith)
    filter_upwards [eventually_ge_atTop (N₀ + 1)] with k hk
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h2k : (1 : ℝ) < 2 * k := by linarith
    have hpos : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos h2k
    have hhk : (0 : ℝ) < h (2 * k) := by
      have : (1 : ℝ) ≤ h (2 * k) := by exact_mod_cast hk1.trans (hlow k)
      linarith
    have hup := hN₀ (2 * k) (by omega)
    push_cast at hup
    have hlog : Real.log (h (2 * k)) ≤ (1 + (b - 1) / 2) * Real.log (2 * (k : ℝ)) := by
      calc Real.log (h (2 * k)) ≤ Real.log ((2 * (k : ℝ)) ^ (1 + (b - 1) / 2)) :=
            Real.log_le_log hhk hup
        _ = (1 + (b - 1) / 2) * Real.log (2 * (k : ℝ)) := Real.log_rpow (by linarith) _
    rw [div_lt_iff₀ hpos]
    nlinarith

end Halving
