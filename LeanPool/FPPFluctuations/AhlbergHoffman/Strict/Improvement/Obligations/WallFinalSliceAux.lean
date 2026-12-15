/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks

/-!
# Helpers for `wallFinalSlice`

The deterministic core of the final slice of a wall split (Part V, Section 8.3). A vertex sequence
`z` runs from an index `i₀` to an
index `c'`, its start lies within `ρ'` of the wall `w` and its end within `ρ'` of the wall `w + 1`
in the first `(A,B)`
coordinate, it stays in half the band around a row and never loses more than `4ϱ` in the first
`(A,B)` coordinate. If
`d (ρ' + 4ϱ) ≤ b_back`, with `d = 1 - s²`, then every vertex of the slice satisfies the vertex
conditions of an admissible
crossing between `W_w` and `W_{w+1}` and the drawdown in `u = d ξ₁` is at most `b_back`.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.WallFinalSliceAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The first `(u, y)` coordinate of a scaled vertex is `d` times its first `(A,B)` coordinate. -/
theorem uyCoord_zero (g : RoadGeometry f) (n : ℕ+) (v : ℤ × ℤ) :
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 = (1 - (g.s : ℝ) ^ 2) * abPos g n v 0 := by
  simp [uyCoord, abPos]

/-- The factor `d = 1 - s²` lies in `[0, 1]`. -/
theorem d_mem (g : RoadGeometry f) : 0 ≤ 1 - (g.s : ℝ) ^ 2 ∧ 1 - (g.s : ℝ) ^ 2 ≤ 1 := by
  have h0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have h1 : (g.s : ℝ) < 1 / 4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    simpa using h
  constructor <;> nlinarith

/-- The vertex conditions of an admissible crossing for a vertex sequence with a controlled start,
end and drawdown.
-/
theorem slice_vertex (g : RoadGeometry f) (n : ℕ+) (ϱ ρ' : ℝ)
    (hback : (1 - (g.s : ℝ) ^ 2) * (ρ' + 4 * ϱ) ≤ backAllowance g)
    (z : ℕ → ℤ × ℤ) (i₀ c' : ℕ) (w : ℤ)
    (hstart : |abPos g n (z i₀) 0 - (w : ℝ)| ≤ ρ')
    (hend : |abPos g n (z c') 0 - ((w : ℝ) + 1)| ≤ ρ')
    (hdraw : ∀ k k', i₀ ≤ k → k ≤ k' → k' ≤ c' →
      abPos g n (z k) 0 - 4 * ϱ ≤ abPos g n (z k') 0)
    (k : ℕ) (hk : i₀ ≤ k) (hkc : k ≤ c') :
    ((w : ℤ) : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤
        uyCoord g ((1 / (n : ℝ)) • toPlane (z k)) 0 ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane (z k)) 0 ≤
        (((w : ℤ) : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g := by
  obtain ⟨hd0, hd1⟩ := d_mem g
  rw [uyCoord_zero]
  have h1 := hdraw i₀ k le_rfl hk hkc
  have h2 := hdraw k c' hk hkc le_rfl
  have h3 := (abs_le.1 hstart).1
  have h4 := (abs_le.1 hend).2
  set d := 1 - (g.s : ℝ) ^ 2 with hd
  constructor
  · -- `ξ₁(z k) ≥ w - ρ' - 4ϱ`
    have h5 : (w : ℝ) - ρ' - 4 * ϱ ≤ abPos g n (z k) 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hd0]
  · have h5 : abPos g n (z k) 0 ≤ (w : ℝ) + 1 + ρ' + 4 * ϱ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hd0]

/-- The drawdown of `u = d ξ₁` is at most `b_back` when the drawdown of `ξ₁` is at most `4ϱ` and `4
d ϱ ≤ b_back`.
-/
theorem slice_drawdown (g : RoadGeometry f) (n : ℕ+) (ϱ : ℝ)
    (hback : 4 * (1 - (g.s : ℝ) ^ 2) * ϱ ≤ backAllowance g)
    (v v' : ℤ × ℤ) (h : abPos g n v 0 - 4 * ϱ ≤ abPos g n v' 0) :
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 - backAllowance g ≤
      uyCoord g ((1 / (n : ℝ)) • toPlane v') 0 := by
  obtain ⟨hd0, hd1⟩ := d_mem g
  rw [uyCoord_zero, uyCoord_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hd0]

end AhlbergHoffman.Strict.Improvement.WallFinalSliceAux
