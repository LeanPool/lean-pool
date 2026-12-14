/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Project.Geometry
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import Mathlib.Tactic.Push

/-! Locating a radius-test failure on one retained side of the resampling interval. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped NNReal

section

variable {F : MeasureTheory.Measure ℝ≥0}
  {μ : PtNorm 1} {t : ℝ} {L ρ ρ' T₀ : ℕ} {D D₀ Creg CD σ τ α Pstar Rstar : ℝ}
  {i₀ i₁ i h : ℤ} {f g : Fin 2 → ℤ → EReal} {ω : Config 1}

local notation "κ" => gridCut ρ i
local notation "κ'" => gridCut ρ' i
local notation "lo" => (κ' - (T₀ + 2 : ℕ) * ρ' : ℤ)
local notation "hi" => (κ' + (T₀ + 2 : ℕ) * ρ' : ℤ)
local notation "aM" => (κ - (T₀ + 1 : ℕ) * ρ : ℤ)
local notation "bM" => (κ + (T₀ + 1 : ℕ) * ρ : ℤ)
local notation "W" => scaleW μ (ρ * L) t
local notation "o" => cutSite L i h
local notation "PassWalk" => IsPassTestWalk μ t L i₀ i₁
local notation "wideLo" => (κ - (T₀ + 2 : ℕ) * ρ : ℤ)
local notation "wideHi" => (κ + (T₀ + 2 : ℕ) * ρ : ℤ)

private theorem project_abs_fine_time_cast (hL : 0 < L) {k : ℤ}
    (hk : |(((k * L - o.1 : ℤ)) : ℝ)| ≤ (T₀ : ℝ) * (ρ * L)) :
    i - (T₀ : ℤ) * ρ ≤ k ∧ k ≤ i + (T₀ : ℤ) * ρ := by
  change |((k * L - i * L : ℤ) : ℝ)| ≤ _ at hk
  rw [← sub_mul] at hk
  push_cast at hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [abs_mul, abs_of_pos hL', ← mul_assoc] at hk
  have h := abs_le.mp (le_of_mul_le_mul_right hk hL')
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [h.1]
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [h.2]

private theorem project_fine_interval_left (hL : 0 < L) {k : ℤ}
    (hk : (o.1 : ℝ) - T₀ * (ρ * L) ≤ ((k * L : ℤ) : ℝ)) :
    i - (T₀ : ℤ) * ρ ≤ k := by
  change ((i * L : ℤ) : ℝ) - _ ≤ _ at hk
  push_cast at hk
  rw [← mul_assoc, ← sub_mul] at hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact_mod_cast (le_of_mul_le_mul_right hk hL')

private theorem project_fine_interval_right (hL : 0 < L) {k : ℤ}
    (hk : ((k * L : ℤ) : ℝ) ≤ (o.1 : ℝ) + T₀ * (ρ * L)) :
    k ≤ i + (T₀ : ℤ) * ρ := by
  change _ ≤ ((i * L : ℤ) : ℝ) + _ at hk
  push_cast at hk
  rw [← mul_assoc, ← add_mul] at hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact_mod_cast (le_of_mul_le_mul_right hk hL')

/-- Move a diameter failure clear of the hole or select a sufficiently long portion of
a failed shared-edge interval. The same side is selected for both old walks. -/
theorem project_failed_radius_side (hL : 0 < L) (hρ : 1 ≤ ρ) (hσ : σ ≤ 1) (hτ : 0 < τ)
    (hα : 0 < α) (hCreg : 0 ≤ Creg)
    (hm₀ : aM ≤ lo) (hm₁ : hi ≤ bM)
    (hc : 0 ≤ (T₀ + 2 : ℤ) * ρ')
    (hgap : ((hi - lo : ℤ) : ℝ) ≤ τ * ρ / 5)
    (hmotion : (((hi - lo : ℤ) : ℝ) + 1) / ρ ≤ 1)
    (hsmall : Creg * ((((hi - lo : ℤ) : ℝ) + 1) / ρ) ^ α ≤ τ / 4)
    (hReg : IsRegularRadius F μ t L i₀ i₁ f g Pstar Rstar T₀ D₀ α Creg D CD ρ i h ω)
    (hfail : ¬ RadiusPasses μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω) :
    ∃ (J : Fin 2) (a b a' b' : ℤ)
      (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
      (q : (latticeGraph 1).Walk (cutSite L i₀ a') (cutSite L i₁ b')) (left : Bool),
      PassWalk (f J) (g J) σ D₀ T₀ ρ o ω p ∧ PassWalk (f J) (g J) σ D₀ T₀ ρ o ω q ∧
      ((∃ k : ℤ, aM ≤ k ∧ k ≤ bM ∧ (if left then k ≤ lo else hi ≤ k) ∧
        τ * W / 2 < |((walkCutHeight L k p - walkCutHeight L k q : ℤ) : ℝ)|) ∨
      (∃ a b : ℤ, aM ≤ a ∧ b ≤ bM ∧ (if left then b ≤ lo else hi ≤ a) ∧
        τ * ρ ≤ 5 * ((b - a : ℤ) : ℝ) ∧
        ∀ e ∈ walkEdgeSet p, e ∈ walkEdgeSet q → ¬ (a ≤ layerOf L e ∧ layerOf L e < b))) := by
  classical
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast (show 0 < ρ by omega)
  have hW : 0 ≤ W := sq_nonneg _
  have hord : lo ≤ hi := by
    push_cast
    omega
  have hwide₀ : wideLo ≤ aM := by
    have hh := Nat.cast_nonneg (α := ℤ) ρ
    push_cast
    linarith only [hh]
  have hwide₁ : bM ≤ wideHi := by
    have hh := Nat.cast_nonneg (α := ℤ) ρ
    push_cast
    linarith only [hh]
  obtain ⟨hLM, hRM⟩ := project_grid_middle_contains T₀ ρ hρ i
  have hhalf : τ * W / 2 ≤ τ * W := half_le_self (mul_nonneg hτ.le hW)
  by_cases hd : RadiusDiameter μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω
  · have hs : ¬ RadiusSharesEdges μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω :=
      fun hs => hfail ⟨hd, hs⟩
    unfold RadiusSharesEdges at hs
    push Not at hs
    obtain ⟨J, a, b, a', b', p, q, hp, hq, l, r, h₀, h₁, hlen, hnone⟩ := hs
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hlen' : τ * ρ ≤ ((r - l : ℤ) : ℝ) := by
      rw [← mul_assoc] at hlen
      push_cast at hlen ⊢
      exact le_of_mul_le_mul_right hlen hL'
    have h₀' := hLM.trans (project_fine_interval_left (h := h) hL h₀)
    have h₁' := (project_fine_interval_right (h := h) hL h₁).trans hRM
    have hh := project_interval_retained (mul_pos hτ hρ') hord hlen' hgap
    rcases hh with ⟨m, _, hm, hside, hsize⟩ | ⟨m, hm, _, hside, hsize⟩
    · refine ⟨J, a, b, a', b', p, q, true, hp, hq,
        Or.inr ⟨l, m, h₀', hm.trans h₁', hside, hsize, ?_⟩⟩
      exact fun e hep heq hh => not_lt_of_ge (hnone e hep heq hh.1) (hh.2.trans_le hm)
    · refine ⟨J, a, b, a', b', p, q, false, hp, hq,
        Or.inr ⟨m, r, h₀'.trans hm, h₁', hside, hsize, ?_⟩⟩
      exact fun e hep heq hh => not_lt_of_ge (hnone e hep heq (hm.trans hh.1)) hh.2
  · unfold RadiusDiameter at hd
    push Not at hd
    obtain ⟨J, a, b, a', b', p, q, hp, hq, k, _, _, htime, hdist⟩ := hd
    obtain ⟨h₀, h₁⟩ := project_abs_fine_time_cast (h := h) hL htime
    have h₀' := hLM.trans h₀
    have h₁' := h₁.trans hRM
    by_cases hkl : k ≤ lo
    · exact ⟨J, a, b, a', b', p, q, true, hp, hq,
        Or.inl ⟨k, h₀', h₁', hkl, hhalf.trans_lt hdist⟩⟩
    by_cases hkr : hi ≤ k
    · exact ⟨J, a, b, a', b', p, q, false, hp, hq,
        Or.inl ⟨k, h₀', h₁', hkr, hhalf.trans_lt hdist⟩⟩
    have hklo : lo ≤ k := le_of_not_ge hkl
    have hkhi : k ≤ hi := le_of_not_ge hkr
    have hklr : |k - lo| ≤ ρ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hklo)]
      apply (Int.cast_le (R := ℝ)).mp
      have hh := (div_le_iff₀ hρ').mp hmotion
      push_cast at hh ⊢
      have h := (Int.cast_le (R := ℝ)).mpr hkhi
      push_cast at h
      linarith only [hh, h]
    have hmotion' : ((|((k - lo : ℤ) : ℝ)| + 1) / ρ) ^ α ≤
        ((((hi - lo : ℤ) : ℝ) + 1) / ρ) ^ α := by
      have hh := (Int.cast_le (R := ℝ)).mpr hkhi
      have hn := (Int.cast_le (R := ℝ)).mpr hklo
      refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ hρ'.le) hα.le
      push_cast at hh hn ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hn)]
      linarith only [hh]
    have hmove (a b : ℤ) (p : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b))
        (hp : PassWalk (f J) (g J) σ D₀ T₀ ρ o ω p) :
        |lineOffset t 0 (cutSite L k (walkCutHeight L k p) - cutSite L lo (walkCutHeight L lo p))| ≤
          τ * W / 4 := by
      have h := (hReg.2.1 J a b p (isPassTestWalk_of_le μ t L i₀ i₁ (f J) (g J) hσ le_rfl T₀ ρ o ω p
      hp)).2 k lo (hwide₀.trans h₀') (h₁'.trans hwide₁)
        (hwide₀.trans hm₀) (hord.trans (hm₁.trans hwide₁)) hklr
      have hf := mul_le_mul_of_nonneg_right hsmall hW
      exact h.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmotion' hCreg) hW).trans (by linarith only [hf]))
    exact ⟨J, a, b, a', b', p, q, true, hp, hq, Or.inl ⟨lo, hm₀, hord.trans hm₁, le_rfl,
      project_cut_gap_after_move t L k lo _ _ _ _ (τ * W) hdist (hmove a b p hp) (hmove a' b' q
      hq)⟩⟩

end

end FPPCurvature
