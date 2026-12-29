/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalFiniteGas
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Thermal Rooted Activity -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Number of sites in the competitor difference set reached by an occupied filling. -/
def fillCoverage {V Γ : Type*} (E : Finset V) (fills : Γ → V → Bool) (γ : Γ) : ℕ :=
  (E.filter (fun p => fills γ p = true)).card

theorem planar_min_cap (a C mass w : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C) (hm : 0 ≤ mass) (hw : 0 ≤ w)
    (hset : a ≤ w) (hfill : a ≤ (C * mass) ^ 2) : a ≤ C * mass * Real.sqrt w :=
  by
  have h₁ := mul_le_mul hfill hset ha (sq_nonneg (C * mass))
  have h₂ : (C * mass * Real.sqrt w) ^ 2 = (C * mass) ^ 2 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
  have hn : 0 ≤ C * mass * Real.sqrt w := mul_nonneg (mul_nonneg hC hm) (Real.sqrt_nonneg _)
  nlinarith only [h₁, h₂, ha, hn, show a * a = a ^ 2 by ring,
    sq_nonneg (a - C * mass * Real.sqrt w)]

theorem sum_coverage_swap {V Γ : Type*} [Fintype Γ] (E : Finset V) (fills : Γ → V → Bool)
    (f : Γ → ℝ) :
    ∑ γ, f γ * (fillCoverage E fills γ : ℝ) =
      ∑ p ∈ E, ∑ γ ∈ univ.filter (fun γ => fills γ p = true), f γ :=
  by
  classical
  simp_rw [fillCoverage, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, mul_one]
  simp_rw [sum_filter]
  exact sum_comm

theorem positive_geometric_series {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    HasSum (fun m : ℕ => if m = 0 then 0 else ρ ^ m) (ρ / (1 - ρ)) :=
  by
  let F := fun m : ℕ => if m = 0 then (0 : ℝ) else ρ ^ m
  have hshift : HasSum (fun m : ℕ => F (m + 1)) (ρ / (1 - ρ)) := by
    simpa [F, pow_succ, div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_lt_one h₀ h₁).mul_right ρ
  simpa [F] using (hasSum_nat_add_iff (f := F) 1).1 hshift

/-- Rooted object-count bound converts the activity sum of all fillings reaching one site
into the exact geometric tail starting at mass one. -/
theorem per_site_activity_bound {Γ : Type*} [Fintype Γ] (hit : Γ → Bool)
    (mass : Γ → ℕ) (hm : ∀ γ, 0 < mass γ) (D u : ℝ) (hD : 0 ≤ D) (hu : 0 ≤ u) (hρ : D * u < 1)
    (hcount :
      ∀ k : ℕ, ((univ.filter (fun γ => hit γ = true ∧ mass γ = k)).card : ℝ) ≤ D ^ k) :
    (∑ γ ∈ univ.filter (fun γ => hit γ = true), u ^ (mass γ)) ≤ D * u / (1 - D * u) := by
  classical
  let S := (univ : Finset Γ).filter (fun γ => hit γ = true)
  let T := S.image mass
  have hT : ∀ γ ∈ S, mass γ ∈ T := fun _ h => mem_image_of_mem _ h
  change (∑ γ ∈ S, u ^ (mass γ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hT]
  have hstep :
    (∑ k ∈ T, ∑ γ ∈ S.filter (fun γ => mass γ = k), u ^ (mass γ)) ≤
      ∑ k ∈ T, (if k = 0 then 0 else (D * u) ^ k) :=
    by
    apply sum_le_sum
    intro k hk
    obtain ⟨γ, hγ, hk'⟩ := mem_image.mp hk
    have hkn : k ≠ 0 := by rw [← hk']; exact (hm γ).ne'
    rw [ite_eq_right hkn, mul_pow]
    have he :
      (∑ γ ∈ S.filter (fun γ => mass γ = k), u ^ (mass γ)) =
        ((univ.filter (fun γ => hit γ = true ∧ mass γ = k)).card : ℝ) * u ^ k :=
      by
      have hf :
        S.filter (fun γ => mass γ = k) = univ.filter (fun γ => hit γ = true ∧ mass γ = k) :=
        by
        ext γ
        simp [S]
      rw [hf]
      calc
        _ = ∑ _γ ∈ univ.filter (fun γ => hit γ = true ∧ mass γ = k), u ^ k :=
          by
          apply sum_congr rfl
          intro γ hγ
          rw [(mem_filter.mp hγ).2.2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    exact he.le.trans (mul_le_mul_of_nonneg_right (hcount k) (pow_nonneg hu _))
  refine hstep.trans ?_
  have hsum := positive_geometric_series (mul_nonneg hD hu) hρ
  rw [← hsum.tsum_eq]
  exact hsum.summable.sum_le_tsum T (fun k _ => by split <;> positivity)

/-- The sum used in the planar fault proof follows from the manuscript's rooted
D^mass count and a low activity ρ ≤ 1/9. -/
theorem rooted_planar_activity {V Γ : Type*} [Fintype Γ] (E : Finset V)
    (fills : Γ → V → Bool) (mass : Γ → ℕ) (hm : ∀ γ, 0 < mass γ) (D u C B : ℝ) (hD : 0 ≤ D)
    (hu : 0 ≤ u) (hsmall : D * (u * Real.exp (8 * C * B)) ≤ 1 / 9)
    (hcount :
      ∀ p ∈ E,
        ∀ k : ℕ, ((univ.filter (fun γ => fills γ p = true ∧ mass γ = k)).card : ℝ) ≤ D ^ k) :
    ∑ γ, u ^ (mass γ) * (fillCoverage E fills γ : ℝ) * Real.exp (8 * C * B * mass γ) ≤
      (E.card : ℝ) / 8 :=
  by
  classical
  let a := u * Real.exp (8 * C * B)
  let ρ := D * a
  have ha : 0 ≤ a := mul_nonneg hu (Real.exp_nonneg _)
  have hρ : ρ ≤ 1 / 9 := hsmall
  have hρ' : ρ < 1 := by linarith
  have hr : ρ / (1 - ρ) ≤ 1 / 8 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have he (γ : Γ) :
    u ^ (mass γ) * (fillCoverage E fills γ : ℝ) * Real.exp (8 * C * B * mass γ) =
      a ^ (mass γ) * (fillCoverage E fills γ : ℝ) :=
    by
    unfold a
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (mass γ : ℝ) (8 * C * B)]
    ring
  simp_rw [he]
  rw [sum_coverage_swap]
  calc
    _ ≤ ∑ _p ∈ E, (1 / 8 : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact
        (per_site_activity_bound (fun γ => fills γ p) mass hm D a hD ha hρ'
              (hcount p hp)).trans
          hr
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end
end U1.OpenFace
