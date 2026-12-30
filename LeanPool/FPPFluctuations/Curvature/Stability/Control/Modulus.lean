/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Position
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The shorter-scale grid and the modulus estimate of pl:2789–2793. -/

public section

open MeasureTheory CurvatureVariance FPPLattice SimpleGraph Set
open scoped ENNReal

namespace FPPCurvature

/-- Absorb the number of grid rectangles into the exponential tail. -/
theorem visitControl_grid_tail {A c H M v : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hH : 0 ≤ H) (hM : 0 < M) (hv : c * H + 2 * Real.log M ≤ c * v) :
    A * H * M ^ 2 * Real.exp (-(c * v)) ≤ (2 * A / c) * Real.exp (-(c / 2 * H)) := by
  have he : Real.exp (-(c * v)) ≤ Real.exp (-(c * H) - 2 * Real.log M) :=
    Real.exp_le_exp.mpr (by linarith only [hv])
  have heH : c / 2 * H ≤ Real.exp (c / 2 * H) := by
    linarith only [Real.add_one_le_exp (c / 2 * H)]
  have heq : Real.exp (2 * Real.log M) = M ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.exp_natCast_mul, Real.exp_log hM]
  calc
    _ ≤ A * H * M ^ 2 * Real.exp (-(c * H) - 2 * Real.log M) := by gcongr
    _ = (2 * A / c) * (c / 2 * H) * Real.exp (-(c / 2 * H)) * Real.exp (-(c / 2 * H)) := by
      rw [Real.exp_sub, heq, show -(c * H) = -(c / 2 * H) + -(c / 2 * H) by ring, Real.exp_add]
      field_simp
    _ ≤ (2 * A / c) * Real.exp (c / 2 * H) * Real.exp (-(c / 2 * H)) *
          Real.exp (-(c / 2 * H)) := by gcongr
    _ = _ := by
      rw [mul_assoc (2 * A / c), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem visitControl_modulus_arithmetic {Q q k M H D c C A X : ℝ}
    (hQ : 0 < Q) (hq : 0 < q) (hk : 0 < k) (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 < C) (hA : 0 ≤ A)
    (hscale : k * M ^ (1 / 10 : ℝ) * q ≤ Q)
    (hcost : c * X / q ≤ D * H * Q + C * (A * (H + Real.log M) + 2) * q) :
    X ≤ (D / (c * k) + C * (11 * A + 2) / (c * k ^ 2)) *
      H * M ^ (-(1 / 10 : ℝ)) * Q ^ 2 := by
  let R := M ^ (1 / 10 : ℝ)
  have hR : 1 ≤ R := Real.one_le_rpow hM (by norm_num)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hlog : Real.log M ≤ 10 * R := by
    have hh := Real.log_le_rpow_div (zero_le_one.trans hM) (show (0 : ℝ) < 1 / 10 by norm_num)
    change Real.log M ≤ R / (1 / 10) at hh
    linarith only [hh]
  have hHR : H ≤ H * R := le_mul_of_one_le_right hH₀ hR
  have hRH : R ≤ H * R := le_mul_of_one_le_left hR₀.le hH
  have hHR' : 1 ≤ H * R := hH.trans hHR
  have hv : A * (H + Real.log M) + 2 ≤ (11 * A + 2) * (H * R) := by
    have h := mul_le_mul_of_nonneg_left (show H + Real.log M ≤ 11 * (H * R) by
      linarith only [hlog, hHR, hRH]) hA
    linarith only [h, hHR']
  have hqR : R * q ≤ Q / k := by
    apply (le_div_iff₀ hk).2
    calc
      (R * q) * k = k * R * q := by ring
      _ ≤ Q := hscale
  have hterm₁ : D * H * Q * (R * q) ≤ D * H * Q * (Q / k) := by gcongr
  have hterm₂ : C * (A * (H + Real.log M) + 2) * q * (R * q) ≤
      C * (11 * A + 2) * H * (Q / k) ^ 2 := by
    calc
      _ ≤ C * ((11 * A + 2) * (H * R)) * q * (R * q) := by gcongr
      _ = C * (11 * A + 2) * H * (R * q) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hmul := mul_le_mul_of_nonneg_right hcost (show 0 ≤ R * q by positivity)
  have hcancel : c * X / q * (R * q) = X * (c * R) := by
    field_simp
  rw [hcancel, add_mul] at hmul
  rw [Real.rpow_neg (zero_le_one.trans hM)]
  refine le_of_mul_le_mul_right ?_ (mul_pos hc hR₀)
  calc
    X * (c * R) ≤ D * H * Q * (Q / k) + C * (11 * A + 2) * H * (Q / k) ^ 2 :=
      hmul.trans (add_le_add hterm₁ hterm₂)
    _ = _ := by
      change _ = (D / (c * k) + C * (11 * A + 2) / (c * k ^ 2)) * H * R⁻¹ * Q ^ 2 * (c * R)
      field_simp

/-- The exceptional set for the shorter-scale grid and the resulting bound on a short-span piece. -/
theorem visitControl_modulus_exception (P : Measure (Config 1)) (μ : PtNorm 1)
    {t h a n m M H B D k c C A : ℝ}
    (hm : 0 < m) (hmn : M * m = n) (hM : 1 ≤ M) (hH : 1 ≤ H)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 0 < k) (hc : 0 < c) (hC : 0 < C) (hA : 0 ≤ A)
    (hq : 0 < scaleR μ m t) (hQ : 0 < scaleR μ n t)
    (hwidth : scaleW μ n t ≤ M * scaleW μ m t)
    (hscale : k * M ^ (1 / 10 : ℝ) * scaleR μ m t ≤ scaleR μ n t)
    (hrect : ∀ a' b' final, P (visitControlBadRect μ t m a' b' (A * (H + Real.log M)) c C final) ≤
      ENNReal.ofReal (C * Real.exp (-(c * (A * (H + Real.log M)))))) :
    ∃ E : Set (Config 1), P E ≤ ENNReal.ofReal
        (4 * (2 * B + 1) * C * H * M ^ 2 * Real.exp (-(c * (A * (H + Real.log M))))) ∧
      ∀ ω ∉ E, ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
        a ≤ x.1 → (x.1 : ℝ) ≤ a + n → |lineOffset t h x| ≤ B * H * scaleW μ n t →
        |(y.1 : ℝ) - x.1| ≤ 2 * m →
        reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ D * H * scaleR μ n t →
        |lineOffset t h y - lineOffset t h x| ≤
          (D / (c * k) + C * (11 * A + 2) / (c * k ^ 2)) * H *
            M ^ (-(1 / 10 : ℝ)) * scaleW μ n t := by
  have hH₀ := zero_le_one.trans hH
  have hM₀ := zero_le_one.trans hM
  let b := h - B * H * scaleW μ n t
  obtain ⟨E, hEP, hE⟩ := visitControl_grid P μ (t := t) (a := a) (b := b) (L := M)
    (B := 2 * B * H * M) hm hq hM₀ (by positivity) hc hC hrect
  refine ⟨E, hEP.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hMH : 1 ≤ H * M := by
      exact one_le_mul_of_one_le_of_one_le hH hM
    have h₁ : M + 1 ≤ 2 * M := by linarith only [hM]
    have h₂ : 2 * B * H * M + 1 ≤ (2 * B + 1) * H * M := by
      nlinarith only [hMH]
    calc
      _ ≤ 2 * (2 * M) * ((2 * B + 1) * H * M) * C *
          Real.exp (-(c * (A * (H + Real.log M)))) := by gcongr
      _ = _ := by ring
  · intro ω hω x y π hx hx' hy hd hπ
    have hbase : lineOffset t 0 x = lineOffset t h x + h := by unfold lineOffset; ring
    have hmul := mul_le_mul_of_nonneg_left hwidth (show 0 ≤ B * H by positivity)
    have hlow := hE ω hω x y π false hx (by rwa [hmn])
      (show b ≤ lineOffset t 0 x by dsimp [b]; linarith only [hbase, (abs_le.mp hy).1])
      (show lineOffset t 0 x ≤ b + (2 * B * H * M) * scaleW μ m t by
        dsimp [b]
        linarith only [hbase, (abs_le.mp hy).2, hmul, show
          2 * B * H * M * scaleW μ m t = 2 * (B * H * (M * scaleW μ m t)) by ring])
      2 (le_trans (le_abs_self _) hd) (by norm_num)
    rw [visitControl_offset_sub t h] at hlow
    apply visitControl_modulus_arithmetic hQ hq hk hM hH hD hc hC hA hscale
    linarith only [hlow, hπ]

/-- Two visits admit a middle walk in at least one of their two possible orders. -/
theorem visitControl_exists_middle_walk {x y u v : Vertex 1} {π : (latticeGraph 1).Walk x y}
    (hu : u ∈ π.support) (hv : v ∈ π.support) :
    (∃ (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
        (r : (latticeGraph 1).Walk v y), π = p.append (q.append r)) ∨
    (∃ (p : (latticeGraph 1).Walk x v) (q : (latticeGraph 1).Walk v u)
        (r : (latticeGraph 1).Walk u y), π = p.append (q.append r)) := by
  obtain ⟨p, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hu
  rcases (Walk.mem_support_append_iff p r).mp hv with hv | hv
  · obtain ⟨p', q, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
    exact Or.inr ⟨p', q, r, (Walk.append_assoc p' q r).symm⟩
  · obtain ⟨q, r', rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
    exact Or.inl ⟨p, q, r', rfl⟩

end FPPCurvature
