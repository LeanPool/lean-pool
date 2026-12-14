/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Summation of comparisons on successive dyadic intervals (pl:3305–3315). -/

public section

open Filter Set
open scoped Topology

namespace FPPCurvature

private theorem iterate_dyadic_compare {g : ℝ → ℝ} {β K δ : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hstep : ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a → b ≤ δ →
      |g b - g a| ≤ K * b ^ β) :
    ∀ a b, 0 < a → a ≤ b → b ≤ δ → |g b - g a| ≤ K / (1 - (1 / 2 : ℝ) ^ β) * b ^ β := by
  let q := (1 / 2 : ℝ) ^ β
  let L := K / (1 - q)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hL : 0 < L := div_pos hK (sub_pos.mpr hq₁)
  have hsum : K + L * q = L := by
    have h := (div_mul_cancel₀ K (sub_pos.mpr hq₁).ne')
    change L * (1 - q) = K at h
    linarith
  have hK' : K ≤ L := by nlinarith only [hsum, mul_nonneg hL.le hq₀]
  have haux (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ δ)
      (hn : b ≤ (2 : ℝ) ^ n * a) : |g b - g a| ≤ L * b ^ β := by
    induction n generalizing b with
    | zero =>
      rw [pow_zero, one_mul] at hn
      rw [hab.antisymm hn, sub_self, abs_zero]
      exact mul_nonneg hL.le (Real.rpow_nonneg (ha.le.trans hab) _)
    | succ n ih =>
      have hb₀ : 0 < b := ha.trans_le hab
      by_cases hba : b ≤ 2 * a
      · exact (hstep a b ha hab hba hb).trans
          (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hb₀.le _))
      have hh : 0 < b / 2 := by positivity
      have hhδ : b / 2 ≤ δ := by linarith
      have hhstep := hstep (b / 2) b hh (by linarith) (by linarith) hb
      have hhn : b / 2 ≤ (2 : ℝ) ^ n * a := by
        rw [pow_succ] at hn
        linarith
      have hhbound := ih (b / 2) (by linarith) hhδ hhn
      have hrpow : (b / 2) ^ β = q * b ^ β := by
        rw [show b / 2 = (1 / 2 : ℝ) * b by ring,
          Real.mul_rpow (by norm_num) hb₀.le]
      calc
        _ ≤ |g b - g (b / 2)| + |g (b / 2) - g a| := abs_sub_le _ _ _
        _ ≤ K * b ^ β + L * (b / 2) ^ β := add_le_add hhstep hhbound
        _ = L * b ^ β := by rw [hrpow, ← mul_assoc, ← add_mul, hsum]
  intro a b ha hab hb
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b / a) (show (1 : ℝ) < 2 by norm_num)
  exact haux n a b ha hab hb ((div_le_iff₀ ha).1 hn.le)

private theorem iterate_cauchy_limit {g : ℝ → ℝ} {β L δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ)
    (hpair : ∀ a b, 0 < a → a ≤ b → b ≤ δ → |g b - g a| ≤ L * b ^ β) :
    ∃ G : ℝ, Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 G) ∧
      ∀ a, 0 < a → a ≤ δ → |g a - G| ≤ L * a ^ β := by
  have hpow : Tendsto (fun x : ℝ => L * x ^ β) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul L
    simpa only [Real.zero_rpow hβ.ne', mul_zero] using h
  have hC : Cauchy (map g (𝓝[>] (0 : ℝ))) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    let s := {x : ℝ | x ∈ Ioo 0 δ ∧ L * x ^ β < ε}
    have hs : s ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (Ioo_mem_nhdsGT hδ) (hpow.eventually (gt_mem_nhds hε))
    refine ⟨g '' s, image_mem_map hs, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    change a ∈ Ioo 0 δ ∧ L * a ^ β < ε at ha
    change b ∈ Ioo 0 δ ∧ L * b ^ β < ε at hb
    rcases le_total a b with hab | hba
    · rw [dist_comm, Real.dist_eq]
      exact (hpair a b ha.1.1 hab hb.1.2.le).trans_lt hb.2
    · rw [Real.dist_eq]
      exact (hpair b a hb.1.1 hba ha.1.2.le).trans_lt ha.2
  obtain ⟨G, hG⟩ := cauchy_map_iff_exists_tendsto.1 hC
  refine ⟨G, hG, fun a ha had => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.sub hG).abs)
  filter_upwards [Ioo_mem_nhdsGT ha] with x hx
  exact hpair x a hx.1 hx.2.le had

/-- A logarithmic comparison at adjacent scales gives a positive limit with a power rate. -/
theorem iterate_limit_of_log_steps (A : ℝ → ℝ → ℝ) {β K δ m M : ℝ}
    (hβ : 0 < β) (hK : 0 < K) (hδ : 0 < δ) (hm : 0 < m)
    (hpos : ∀ t, |t| ≤ 1 → ∀ a, 0 < a → a ≤ δ → 0 < A t a)
    (hbase : ∀ t, |t| ≤ 1 → m ≤ A t δ ∧ A t δ ≤ M)
    (hstep : ∀ t, |t| ≤ 1 → ∀ a b, 0 < a → a ≤ b → b ≤ 2 * a → b ≤ δ →
      |Real.log (A t b) - Real.log (A t a)| ≤ K * b ^ β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t, |t| ≤ 1 →
      ∃ V : ℝ, Tendsto (A t) (𝓝[>] (0 : ℝ)) (𝓝 V) ∧ c ≤ V ∧ V ≤ C ∧
        ∀ a, 0 < a → a ≤ δ → |A t a - V| ≤ C * a ^ β := by
  let L := K / (1 - (1 / 2 : ℝ) ^ β)
  have hL : 0 < L := div_pos hK (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ))
  have hM : 0 < M := hm.trans_le ((hbase 0 (by norm_num)).1.trans (hbase 0 (by norm_num)).2)
  let lo := Real.log m - L * δ ^ β
  let hi := Real.log M + L * δ ^ β
  refine ⟨Real.exp lo, Real.exp hi * (1 + L), Real.exp_pos _, by positivity, ?_⟩
  intro t ht
  let g := fun a => Real.log (A t a)
  have hp := iterate_dyadic_compare hβ hK (hstep t ht)
  obtain ⟨G, hG, hrate⟩ := iterate_cauchy_limit (g := g) hβ hδ hp
  have hlo (a : ℝ) (ha : 0 < a) (had : a ≤ δ) : lo ≤ g a := by
    have h := (abs_le.mp (hp a δ ha had le_rfl)).2
    have hbase' := Real.log_le_log hm (hbase t ht).1
    change g δ - g a ≤ L * δ ^ β at h
    dsimp [lo, g] at *
    linarith
  have hhi (a : ℝ) (ha : 0 < a) (had : a ≤ δ) : g a ≤ hi := by
    have h := (abs_le.mp (hp a δ ha had le_rfl)).1
    have hbase' := Real.log_le_log (hpos t ht δ hδ le_rfl) (hbase t ht).2
    change -(L * δ ^ β) ≤ g δ - g a at h
    dsimp [hi, g] at *
    linarith
  have hloG : lo ≤ G := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hG
    filter_upwards [Ioo_mem_nhdsGT hδ] with a ha using hlo a ha.1 ha.2.le
  have hhiG : G ≤ hi := by
    apply le_of_tendsto_of_tendsto hG tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hδ] with a ha using hhi a ha.1 ha.2.le
  have hv : Tendsto (A t) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp G)) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp hG).congr'
    filter_upwards [Ioo_mem_nhdsGT hδ] with a ha
    exact Real.exp_log (hpos t ht a ha.1 ha.2.le)
  refine ⟨Real.exp G, hv, Real.exp_monotone hloG, ?_, ?_⟩
  · exact (Real.exp_monotone hhiG).trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))
  intro a ha had
  have hmv := (convex_Iic hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.exp) (f' := Real.exp) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_monotone hx)
    hhiG (hhi a ha had)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show Real.exp (g a) = A t a from
    Real.exp_log (hpos t ht a ha had)] at hmv
  exact hmv.trans ((mul_le_mul_of_nonneg_left (hrate a ha had) (Real.exp_pos _).le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le) (Real.rpow_nonneg ha.le _)))

end FPPCurvature
