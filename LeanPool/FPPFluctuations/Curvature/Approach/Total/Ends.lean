/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
public import Mathlib.Algebra.Order.Round
import LeanPool.FPPFluctuations.Curvature.Approach.Total.BoxBounds
import Mathlib.Tactic.Linarith

/-! The layer-end event and its connections in the shifted box. -/

public section

open Set
namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The layer-end event from l:ends at the packet scale. -/
@[expose] def encounterLayerEnds (μ : PtNorm 1) (k : ℕ) (t Cp Bp : ℝ) : Set (Config 1) :=
{ω | ∀ (i : ℤ) (v : Vertex 1), |(v.1 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 4 →
            |(v.2 0 : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 4 →
            i * ((k : ℤ) ^ 19) ≤ v.1 → v.1 ≤ (i + 1) * ((k : ℤ) ^ 19) →
            (∃ π : (latticeGraph 1).Walk
                (cutSite ((k ^ 19)) i (round ((v.2 0 : ℝ) - t * (v.1 - i * (k ^ 19))))) v,
              IsLayeredWalk ((k ^ 19)) i (i + 1) π ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
                Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleR μ ((k ^ 19)) t ∧
              ∀ x ∈ π.support, |lineOffset t ((v.2 0 : ℝ) - t * v.1) x| ≤
                Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleW μ ((k ^ 19)) t) ∧
            (∃ π : (latticeGraph 1).Walk v
                (cutSite ((k ^ 19)) (i + 1)
                  (round ((v.2 0 : ℝ) + t * ((i + 1) * (k ^ 19) - v.1)))),
              IsLayeredWalk ((k ^ 19)) i (i + 1) π ∧
              reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
                Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleR μ ((k ^ 19)) t ∧
              ∀ x ∈ π.support, |lineOffset t ((v.2 0 : ℝ) - t * v.1) x| ≤
                Cp * Real.log ((k : ℝ) ^ 20) ^ Bp * scaleW μ ((k ^ 19)) t)}

theorem encounter_layer_ends_at_vertex (μ : PtNorm 1) (k : ℕ) (t Cp Bp : ℝ)
    (ρ : ℕ) (ω : Config 1) (hEndω : ω ∈ encounterLayerEnds μ k t Cp Bp) (v : Vertex 1) (l : ℤ)
    (hxb : |(v.1 : ℝ)| ≤ (((k ^ 20 : ℕ) : ℝ)) ^ 4)
    (hyb : |(v.2 0 : ℝ)| ≤ (((k ^ 20 : ℕ) : ℝ)) ^ 4)
    (hvl : l * (k ^ 19 : ℕ) ≤ v.1) (hvr : v.1 ≤ (l + 1) * (k ^ 19 : ℕ))
    (hEq : Cp * Real.log ((k ^ 20 : ℕ) : ℝ) ^ Bp * scaleR μ (k ^ 19 : ℕ) t ≤
      scaleR μ ((ρ : ℝ) * (k ^ 19 : ℕ)) t)
    (hEw : Cp * Real.log ((k ^ 20 : ℕ) : ℝ) ^ Bp * scaleW μ (k ^ 19 : ℕ) t ≤
      scaleW μ ((ρ : ℝ) * (k ^ 19 : ℕ)) t) :
    let L := k ^ 19
    let r : ℝ := ρ * L
      let lo := round ((v.2 0 : ℝ) + t * ((l * L : ℝ) - v.1))
      let hiY : ℤ := round ((v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * L) - v.1))
      (∃ p : (latticeGraph 1).Walk (cutSite L l lo) v,
        IsLayeredWalk L l (l + 1) p ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ scaleR μ r t ∧
        ∀ x ∈ p.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) ∧
      (∃ q : (latticeGraph 1).Walk v (cutSite L (l + 1) hiY),
        IsLayeredWalk L l (l + 1) q ∧
        reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ scaleR μ r t ∧
        ∀ x ∈ q.support, |lineOffset t 0 (x - v)| ≤ scaleW μ r t) := by
  dsimp only
  let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
  let L := k ^ 19
  have hnr : ((k : ℝ) ^ 20) = n := by simp only [n, Nat.cast_pow]
  have hEndv := hEndω l v (by simpa only [hnr] using hxb) (by simpa only [hnr] using hyb) hvl hvr
  have hround₁ : (v.2 0 : ℝ) - t * (v.1 - l * (k ^ 19)) =
      (v.2 0 : ℝ) + t * ((l * ((k ^ 19 : ℕ) : ℝ)) - v.1) := by
    simp only [Nat.cast_pow]
    ring
  have hround₂ : (v.2 0 : ℝ) + t * ((l + 1) * (k ^ 19) - v.1) =
      (v.2 0 : ℝ) + t * ((((l + 1 : ℤ) : ℝ) * ((k ^ 19 : ℕ) : ℝ)) - v.1) := by
    simp only [Nat.cast_pow, Int.cast_add, Int.cast_one]
  rw [← hround₁, ← hround₂]
  obtain ⟨⟨p, hp, hp', hpw⟩, q, hq, hq', hqw⟩ := hEndv
  have hoff (x : Vertex 1) : lineOffset t ((v.2 0 : ℝ) - t * v.1) x = lineOffset t 0 (x - v) := by
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  have hpCost : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤
      Cp * Real.log n ^ Bp * scaleR μ L t := by simpa only [hnr, L, Nat.cast_pow] using hp'
  have hqCost : reducedCost μ t (deriv (slopeCost μ) t) ω q ≤
      Cp * Real.log n ^ Bp * scaleR μ L t := by simpa only [hnr, L, Nat.cast_pow] using hq'
  refine ⟨⟨p, hp, hpCost.trans hEq, ?_⟩, ⟨q, hq, hqCost.trans hEq, ?_⟩⟩
  · intro x hx
    rw [← hoff]
    refine le_trans ?_ hEw
    simpa only [hnr, L, Nat.cast_pow] using hpw x hx
  · intro x hx
    rw [← hoff]
    refine le_trans ?_ hEw
    simpa only [hnr, L, Nat.cast_pow] using hqw x hx

theorem encounter_box_inside_large (n r K W x y : ℝ)
    (hK : 0 < K) (hlarge : 10 + 5 * K ≤ n) (hr : r ≤ n) (hW : W ≤ K * n)
    (hx : x ≤ n ^ 3 + 4 * r) (hy : y ≤ n ^ 3 + 5 * r + 5 * W) :
    x ≤ n ^ 4 ∧ y ≤ n ^ 4 := by
  have hn : 1 ≤ n := by linarith only [hlarge, hK]
  have hn₃ : n ≤ n ^ 3 := le_self_pow₀ hn (by decide)
  have hc : 5 + 5 * K ≤ n - 1 := by linarith only [hlarge]
  have hprod := mul_le_mul_of_nonneg_right hc (show 0 ≤ n ^ 3 by positivity)
  have hprod' := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ n - 1 by linarith only [hlarge, hK])
    (show 0 ≤ n ^ 3 by positivity)
  have hKn := mul_le_mul_of_nonneg_left hn₃ hK.le
  constructor
  · linarith only [hx, hr, hprod', hn₃]
  · linarith only [hy, hr, hW, hprod, hKn, hn₃]

end FPPCurvature
