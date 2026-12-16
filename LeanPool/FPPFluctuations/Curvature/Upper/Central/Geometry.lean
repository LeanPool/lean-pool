/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Upper.Shape.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Rounding and translating the successive faces of the chord (pl:1182–1187). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)

theorem upper_central_adaptedR (σ : ℤ) (n t : ℝ) (q : Vertex 1) :
    upperAdaptedR σ n t q = (corColumn σ q : ℝ) / ((1 + σ * t) * n) := by
  simp only [upperAdaptedR, corColumn, Int.cast_add, Int.cast_mul]

theorem upper_central_adaptedY (σ : ℤ) {n : ℝ} (hn : n ≠ 0) {t : ℝ}
    (_hΛ : 1 + (σ : ℝ) * t ≠ 0) (w : ℝ) (q : Vertex 1) :
    upperAdaptedY σ n t w q =
      ((q.2 0 : ℝ) - t * (corColumn σ q : ℝ) / (1 + σ * t)) / (w / (1 + σ * t)) := by
  unfold upperAdaptedY
  rw [upper_central_adaptedR]
  congr 1
  field_simp

theorem upper_central_rounded_origin_box (σ : ℤ) {t : ℝ} (ht : |t| ≤ 1) (hσ : |σ| ≤ 1)
    (hΛ : 0 < 1 + (σ : ℝ) * t) {s n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hs : (s : ℝ) / ((1 + σ * t) * n) ≤ R) (hRn : R + 1 ≤ n) :
    let o := corVtx σ s ⌊t * (s : ℝ) / (1 + σ * t)⌋
    |(o.1 : ℝ)| ≤ (n : ℝ) ^ 2 ∧ |(o.2 0 : ℝ)| ≤ (n : ℝ) ^ 2 := by
  intro o
  let L := 1 + (σ : ℝ) * t
  let a := (s : ℝ) / L
  let m := ⌊t * (s : ℝ) / L⌋
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hΛ.le
  have haR : a ≤ R * n := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hn₁)).mp
    simpa only [a, L, div_div] using hs
  have hm : |(m : ℝ) - t * a| ≤ 1 := by
    simpa only [a, m, mul_div_assoc] using sc_tight_round_dist (t * (s : ℝ) / L)
  have ho : (o.1 : ℝ) = a - σ * ((m : ℝ) - t * a) := by
    change (((s : ℤ) - σ * m : ℤ) : ℝ) = _
    push_cast
    have he : a * L = (s : ℝ) := div_mul_cancel₀ _ hΛ.ne'
    dsimp only [L] at he
    linarith only [he]
  have hσ' : |(σ : ℝ)| ≤ 1 := by exact_mod_cast hσ
  have h₁ := (abs_sub a ((σ : ℝ) * ((m : ℝ) - t * a)))
  rw [abs_of_nonneg ha, abs_mul] at h₁
  have h₂ := abs_add_le ((m : ℝ) - t * a) (t * a)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg ha] at h₂
  have hma : |(σ : ℝ)| * |(m : ℝ) - t * a| ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hσ' hm (abs_nonneg _) zero_le_one
  have hta : |t| * a ≤ a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht ha
  have hbound : a + 1 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [haR, hn₁, mul_le_mul_of_nonneg_right hRn (zero_le_one.trans hn₁)]
  refine ⟨?_, ?_⟩
  · rw [ho]
    linarith only [h₁, hma, hbound]
  · change |(m : ℝ)| ≤ _
    linarith only [h₂, hm, hta, hbound]

theorem upper_central_translate_walk (σ : ℤ) (l : ℤ) (N : ℕ) (m : ℤ) (ω : Config 1)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (hu : corColumn σ u = l) (hv : corColumn σ v = l + N) :
    let o := corVtx σ l m
    let i := u.2 0 - m
    let j := v.2 0 - m
    ∃ γ' : (latticeGraph 1).Walk (corVtx σ 0 i) (corVtx σ N j),
      walkCost (translate o ω) γ' = walkCost ω γ ∧
      (∀ q ∈ γ'.support, ∃ z ∈ γ.support, q = z - o) ∧
      corVtx σ N j - corVtx σ 0 i = v - u := by
  intro o i j
  have hui : u - o = corVtx σ 0 i := by
    rw [← corVtx_corColumn σ (u - o), corColumn_sub, hu]
    simp [o, i]
  have hvj : v - o = corVtx σ N j := by
    rw [← corVtx_corColumn σ (v - o), corColumn_sub, hv]
    simp [o, j]
  let γ₀ := γ.map (latticeShift (-o)).toHom
  have hu₀ : latticeShift (-o) u = corVtx σ 0 i := by
    change u + -o = _
    rwa [← sub_eq_add_neg]
  have hv₀ : latticeShift (-o) v = corVtx σ N j := by
    change v + -o = _
    rwa [← sub_eq_add_neg]
  refine ⟨γ₀.copy hu₀ hv₀, ?_, ?_, ?_⟩
  · rw [CurvatureVariance.Infra.Geodesics.walkCost_copy]
    change walkCost (translate o ω) (γ.map (latticeShift (-o)).toHom) = _
    rw [walkCost_map_latticeShift, translate_translate, neg_add_cancel, translate_zero]
  · intro q hq
    rw [Walk.support_copy] at hq
    change q ∈ (γ.map (latticeShift (-o)).toHom).support at hq
    rw [Walk.support_map, List.mem_map] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨z, hz, (sub_eq_add_neg z o).symm⟩
  · rw [← hui, ← hvj, sub_sub_sub_cancel_right]

end FPPCurvature
