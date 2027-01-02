/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.ConeBounds
public import LeanPool.Gichev.Extension.Fibres
public import LeanPool.Gichev.Extension.Residual

/-!
# Fourteen points from three fibres of the squaring map
-/

@[expose] public section

open MvPolynomial
noncomputable section
namespace Conic
/-- Common spherical zeros of the two quintics outside the diagonal cone. -/
def offCone (a b : ℝ) : Set (Fin 3 → ℝ) := {v |
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ eval v (U a b) = 0 ∧ eval v (V a b) = 0 ∧ cone a b v ≠ 0}

/-- Exact decomposition of the four rows in the diagram into three nonempty fibres. -/
theorem Plus.decomposition {a b : ℝ} (p : Plus a b) :
    ∃ r s x y z : ℝ, 0 < r ∧ 0 < s ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    b * r + s < 0 ∧ 0 < a * x + b * y + z ∧
    offCone a b = fibre 0 0 1 ∪ (fibre 0 r s ∪ fibre x y z) := by
  obtain ⟨ha, hc, hb, hbc, hd, he, hf, he'⟩ := p.signs
  obtain ⟨al, au, bl, bu⟩ := p.bounds
  have hef : A b a < -Cc b a := by linarith
  obtain ⟨r, s, hr, hs, hrs, ar⟩ := residual_axis he hef
  obtain ⟨x, y, z, hx, hy, hz, hxy, cr⟩ := residual_intersection ha hc hb hbc hd he hef
  have nr : b * r + s < 0 := by nlinarith only [hrs, mul_pos (show 0 < -b - 1 by linarith) hr]
  have nx : 0 < a * x + b * y + z := by
    nlinarith only [hxy, mul_pos (sub_pos.mpr p.ha) hx, mul_pos (show 0 < b + 5 by linarith) hy]
  refine ⟨r, s, x, y, z, hr, hs, hx, hy, hz, nr, nx, ?_⟩
  ext v
  simp only [offCone, Set.mem_ofPred_eq, U, V, F_eval, cone]
  constructor
  · rintro ⟨h, hu, hv, hw⟩
    rcases mul_eq_zero.mp hu with h₀|h₁
    · have hX : v 0 = 0 := (mul_eq_zero.mp h₀).resolve_right hw
      rcases mul_eq_zero.mp hv with h₂|h₃
      · have hY : v 1 = 0 := (mul_eq_zero.mp h₂).resolve_right hw
        left
        simp [fibre, hX, hY]
        simpa [hX, hY] using h
      · right; left
        refine ⟨by simp [hX], (ar _ _).mp ⟨?_, ?_⟩⟩
        · simpa [hX] using h
        · simpa [hX] using h₃
    · rcases mul_eq_zero.mp hv with h₂|h₃
      · have hY : v 1 = 0 := (mul_eq_zero.mp h₂).resolve_right hw
        simp only [hY, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h h₁
        have hzp := mul_nonneg hc.le (sq_nonneg (v 2))
        have hxp := mul_nonneg ha.le (sq_nonneg (v 0))
        have hX : v 0 ^ 2 = 0 :=
          (mul_eq_zero.mp (show A a b * v 0 ^ 2 = 0 by linarith)).resolve_left ha.ne'
        have hZ : v 2 ^ 2 = 0 :=
          (mul_eq_zero.mp (show Cc a b * v 2 ^ 2 = 0 by linarith)).resolve_left hc.ne'
        exfalso; linarith
      · exact Or.inr (Or.inr ((cr _ _ _).mp ⟨h, h₁, h₃⟩))
  · rintro (⟨hX, hY, hZ⟩|⟨hX, hY, hZ⟩|⟨hX, hY, hZ⟩)
    · have h0 := sq_eq_zero_iff.mp hX
      have h1 := sq_eq_zero_iff.mp hY
      simp [h0, h1, hZ]
    · have h0 := sq_eq_zero_iff.mp hX
      have ⟨h, h'⟩ := (ar _ _).mpr ⟨hY, hZ⟩
      simp only [hY, hZ] at h h'
      simp [h0, hY, hZ, h, h', nr.ne]
    · have ⟨h, h', h''⟩ := (cr _ _ _).mpr ⟨hX, hY, hZ⟩
      exact ⟨h, by rw [h', mul_zero], by rw [h'', mul_zero], by rw [hX, hY, hZ]; exact nx.ne'⟩

theorem Plus.fourteen {a b : ℝ} (p : Plus a b) : (offCone a b).ncard = 14 := by
  obtain ⟨r, s, x, y, z, hr, hs, hx, hy, hz, _, _, eq⟩ := p.decomposition
  rw [eq, fourteen_fibres hr hs hx hy hz]
end Conic
end
