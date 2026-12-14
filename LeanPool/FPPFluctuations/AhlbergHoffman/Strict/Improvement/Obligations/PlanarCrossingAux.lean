/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PlanarCrossingNet
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Two crossing paths meet, from the net form

Assembly of `planarCrossing` from `planarCrossing_net`.
Uniform continuity of the two paths on their compact parameter intervals gives, for each `h > 0`,
equally spaced nets of the two paths with consecutive points at distance at most `h`; the net
theorem
then yields parameters `a, b` with `‖α a - β b‖ ≤ 4 h`.
The continuous function `(a, b) ↦ ‖α a - β b‖` attains its minimum on the compact parameter
rectangle,
and the minimum is at most `4 h` for every `h > 0`, hence it vanishes.
-/

@[expose] public section

open Set Filter Topology

namespace AhlbergHoffman.Strict.Improvement.PlanarCrossingAux

/-- Equally spaced parameters `c₀ + k (c₁ - c₀) / K` with `k ≤ K` lie in `[c₀, c₁]`. -/
lemma net_mem {c₀ c₁ : ℝ} (hc : c₀ ≤ c₁) {K : ℕ} (hK : 0 < K) {k : ℕ} (hk : k ≤ K) :
    c₀ + (k : ℝ) * ((c₁ - c₀) / K) ∈ Icc c₀ c₁ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : 0 ≤ (c₁ - c₀) / K := div_nonneg (sub_nonneg.2 hc) hK'.le
  have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hs), ?_⟩
  calc c₀ + (k : ℝ) * ((c₁ - c₀) / K) ≤ c₀ + (K : ℝ) * ((c₁ - c₀) / K) := by gcongr
    _ = c₁ := by field_simp; ring

/-- The last equally spaced parameter is the right endpoint. -/
lemma net_last (c₀ c₁ : ℝ) {K : ℕ} (hK : 0 < K) :
    c₀ + (K : ℝ) * ((c₁ - c₀) / K) = c₁ := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp
  ring

/-- A continuous path on `[c₀, c₁]` has an equally spaced net with steps of length at most `h`. -/
lemma exists_net (f : ℝ → ℝ × ℝ) (c₀ c₁ : ℝ) (hf : ContinuousOn f (Icc c₀ c₁)) (hc : c₀ ≤ c₁)
    (h : ℝ) (hh : 0 < h) :
    ∃ K : ℕ, 0 < K ∧ ∀ k < K,
      ‖f (c₀ + ((k + 1 : ℕ) : ℝ) * ((c₁ - c₀) / K)) - f (c₀ + (k : ℝ) * ((c₁ - c₀) / K))‖ ≤ h := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) h hh
  obtain ⟨K, hK⟩ := exists_nat_gt ((c₁ - c₀) / δ)
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg (sub_nonneg.2 hc) hδ.le) hK
  have hKpos : 0 < K := by exact_mod_cast hK0
  refine ⟨K, hKpos, fun k hk => ?_⟩
  have hstep : (c₁ - c₀) / K < δ := by
    rw [div_lt_iff₀ hK0]
    rw [div_lt_iff₀ hδ] at hK
    linarith
  have hs : 0 ≤ (c₁ - c₀) / K := div_nonneg (sub_nonneg.2 hc) hK0.le
  have hmem1 := net_mem hc hKpos (Nat.succ_le_of_lt hk)
  have hmem2 := net_mem hc hKpos (Nat.le_of_lt hk)
  have hd : dist (c₀ + ((k + 1 : ℕ) : ℝ) * ((c₁ - c₀) / K)) (c₀ + (k : ℝ) * ((c₁ - c₀) / K)) < δ :=
    by
    rw [Real.dist_eq]
    have : c₀ + ((k + 1 : ℕ) : ℝ) * ((c₁ - c₀) / K) - (c₀ + (k : ℝ) * ((c₁ - c₀) / K)) =
        (c₁ - c₀) / K := by
      push_cast
      ring
    rw [this, abs_of_nonneg hs]
    exact hstep
  have := hδf _ hmem1 _ hmem2 hd
  rw [dist_eq_norm] at this
  exact this.le

/-- For every `h > 0` the two paths come within `4 h` of each other. -/
lemma exists_near (α β : ℝ → ℝ × ℝ) (a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℝ)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hα : ContinuousOn α (Icc a₀ a₁)) (hβ : ContinuousOn β (Icc b₀ b₁))
    (hα₀ : (α a₀).1 ≤ x₀) (hα₁ : x₁ ≤ (α a₁).1)
    (hαy : ∀ a ∈ Icc a₀ a₁, (α a).2 ∈ Icc y₀ y₁)
    (hβ₀ : (β b₀).2 ≤ y₀) (hβ₁ : y₁ ≤ (β b₁).2)
    (hβx : ∀ b ∈ Icc b₀ b₁, (β b).1 ∈ Icc x₀ x₁) (h : ℝ) (hh : 0 < h) :
    ∃ a ∈ Icc a₀ a₁, ∃ b ∈ Icc b₀ b₁, ‖α a - β b‖ ≤ 4 * h := by
  obtain ⟨K, hK, hKα⟩ := exists_net α a₀ a₁ hα ha h hh
  obtain ⟨L, hL, hLβ⟩ := exists_net β b₀ b₁ hβ hb h hh
  obtain ⟨k, hk, l, hl, hkl⟩ := planarCrossing_net h x₀ x₁ y₀ y₁ hh K L
    (fun k : ℕ => α (a₀ + (k : ℝ) * ((a₁ - a₀) / K)))
    (fun l : ℕ => β (b₀ + (l : ℝ) * ((b₁ - b₀) / L)))
    (fun k hk => hKα k hk) (fun l hl => hLβ l hl)
    (by simpa using hα₀) (by simpa only [net_last a₀ a₁ hK] using hα₁)
    (fun k hk => hαy _ (net_mem ha hK hk))
    (by simpa using hβ₀) (by simpa only [net_last b₀ b₁ hL] using hβ₁)
    (fun l hl => hβx _ (net_mem hb hL hl))
  exact ⟨_, net_mem ha hK hk, _, net_mem hb hL hl, hkl⟩

/-- Two continuous paths crossing a rectangle in transverse senses intersect. -/
theorem planarCrossing_aux (α β : ℝ → ℝ × ℝ) (a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : ℝ)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hα : ContinuousOn α (Icc a₀ a₁)) (hβ : ContinuousOn β (Icc b₀ b₁))
    (hα₀ : (α a₀).1 ≤ x₀) (hα₁ : x₁ ≤ (α a₁).1)
    (hαy : ∀ a ∈ Icc a₀ a₁, (α a).2 ∈ Icc y₀ y₁)
    (hβ₀ : (β b₀).2 ≤ y₀) (hβ₁ : y₁ ≤ (β b₁).2)
    (hβx : ∀ b ∈ Icc b₀ b₁, (β b).1 ∈ Icc x₀ x₁) :
    ∃ a ∈ Icc a₀ a₁, ∃ b ∈ Icc b₀ b₁, α a = β b := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ => ‖α z.1 - β z.2‖) (Icc a₀ a₁ ×ˢ Icc b₀ b₁) := by
    refine continuous_norm.comp_continuousOn (ContinuousOn.sub ?_ ?_)
    · exact hα.comp continuousOn_fst (fun z hz => hz.1)
    · exact hβ.comp continuousOn_snd (fun z hz => hz.2)
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(a₀, b₀), left_mem_Icc.2 ha, left_mem_Icc.2 hb⟩ hcont
  refine ⟨z.1, hz.1, z.2, hz.2, ?_⟩
  have hle : ∀ n : ℕ, ‖α z.1 - β z.2‖ ≤ 4 * (1 / ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨a, haI, b, hbI, hab⟩ := exists_near α β a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ ha hb hα hβ hα₀ hα₁
      hαy hβ₀ hβ₁ hβx (1 / ((n : ℝ) + 1)) (by positivity)
    exact (isMinOn_iff.1 hmin (a, b) ⟨haI, hbI⟩).trans hab
  have hlim : Tendsto (fun n : ℕ => 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (4 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4
  have h0 : ‖α z.1 - β z.2‖ ≤ 4 * 0 := ge_of_tendsto' hlim hle
  rw [mul_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end AhlbergHoffman.Strict.Improvement.PlanarCrossingAux
