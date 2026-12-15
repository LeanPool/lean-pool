/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceBandAux

/-!
# Band and drawdown bounds for a regular piece

Source: Part V, Section 8.3: "On a piece outside `𝓘₀`, every fine interval meeting it
chronologically is good. The polygon calculation in
(7.8), now applied to every submotion of this piece with `δ_f = 2ϱ`, gives horizontal drawdown at
most `4 d ϱ`. The path is
within transverse distance `2(1+s)ϱ` of its fine polygon. Since the row is kept until the polygon
leaves the central sub-band, (8.15) and the
tracking bound keep the whole piece in one full row band, with drawdown less than `b_back`. [...]
The first `(A,B)` coordinate increases across this piece. Its
maximum norm displacement is at least `K - 2H_m`. If the negative first coordinate realized that
norm, its size would be at most `4ϱ` by
(7.8). If the second coordinate realized it, its size would be at most `4(1+κ)ϱ/(1-κ) ≤ 12ϱ`. Both
contradict `12ϱ < H_m < K/20`.
Hence the first-coordinate increase is at least `K - 2H_m`."
Deterministic and generic, in `(A,B)` coordinates `ξ k` of the vertices `k ∈ [c, c']` of the piece
(`ξ₁, ξ₂`; `y = ξ₂ + s ξ₁`, `u = d ξ₁` the coordinates of Part V, Section 8).
The fine marks are `ι 0 < … < ι T` and cover the piece (`ι 0 ≤ c`, `c' ≤ ι T`); every fine interval
`[ι a, ι (a+1)]` meeting the piece has trace diameter `≤ 2ϱ`
(`‖ξ k - ξ k'‖ ≤ 2ϱ`; fine exit partition of radius `ϱ`, vertex marks), a good increment (`0 ≤ Δξ₁`,
`|Δξ₂| ≤ κ Δξ₁`: `directionNeighborhood`, with
`κ = s + d ε_f ≤ 1/2`; the interval is not bad, i.e. the piece is outside `𝓘₀`) and its two marks
within `b/4` of the kept row height `Y` (`row_tracking`,
`row_tracking`, the row is constant on the intervals meeting the piece). `Dmin` is a lower bound of
the `(A,B)` maximum-norm displacement of the piece (`K - 2H_m`, by
`marks_cuts_geometry`), `12 ϱ < Dmin`. Conclusions: (a) every vertex of the piece is within `b/4 +
2(1+s)ϱ` of the row `Y`; (b) the first coordinate never
falls by more than `4ϱ` (`ξ₁ k' ≥ ξ₁ k - 4ϱ` for `k ≤ k'`, i.e. `u` falls by at most `4 d ϱ`); (c)
`ξ₁ c' - ξ₁ c ≥ Dmin`. No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- Band, drawdown and first-coordinate progress of a piece whose fine intervals are good and whose
polygon stays in a row (Part V, Section 8.3).
-/
theorem pieceBand (s ϱ κ b Dmin Y : ℝ) (hs : 0 < s) (hs4 : s < 1 / 4) (hϱ : 0 < ϱ) (hκ0 : 0 ≤
  κ) (hκ : κ ≤ 1 / 2)
    (hDmin : 12 * ϱ < Dmin) (ξ : ℕ → Fin 2 → ℝ) (T : ℕ) (ι : ℕ → ℕ) (hι : ∀ a, a < T → ι a < ι (a +
      1))
    (c c' : ℕ) (hcc : c ≤ c') (hcover : ι 0 ≤ c ∧ c' ≤ ι T)
    (hfine : ∀ a, a < T → c ≤ ι (a + 1) → ι a ≤ c' →
      (∀ k k', ι a ≤ k → k ≤ ι (a + 1) → ι a ≤ k' → k' ≤ ι (a + 1) → ‖ξ k - ξ k'‖ ≤ 2 * ϱ) ∧
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0) ∧
      |(ξ (ι a) 1 + s * ξ (ι a) 0) - Y| ≤ b / 4 ∧ |(ξ (ι (a + 1)) 1 + s * ξ (ι (a + 1)) 0) - Y| ≤
        b / 4)
    (hdisp : Dmin ≤ ‖ξ c' - ξ c‖) :
    (∀ k, c ≤ k → k ≤ c' → |(ξ k 1 + s * ξ k 0) - Y| ≤ b / 4 + 2 * (1 + s) * ϱ) ∧
    (∀ k k', c ≤ k → k ≤ k' → k' ≤ c' → ξ k 0 - 4 * ϱ ≤ ξ k' 0) ∧
    Dmin ≤ ξ c' 0 - ξ c 0 := by
  have hfine3 : ∀ a, a < T → c ≤ ι (a + 1) → ι a ≤ c' →
      (∀ k k', ι a ≤ k → k ≤ ι (a + 1) → ι a ≤ k' → k' ≤ ι (a + 1) → ‖ξ k - ξ k'‖ ≤ 2 * ϱ) ∧
      0 ≤ ξ (ι (a + 1)) 0 - ξ (ι a) 0 ∧
      |ξ (ι (a + 1)) 1 - ξ (ι a) 1| ≤ κ * (ξ (ι (a + 1)) 0 - ξ (ι a) 0) :=
    fun a ha h1 h2 =>
      ⟨(hfine a ha h1 h2).1, (hfine a ha h1 h2).2.1, (hfine a ha h1 h2).2.2.1⟩
  have hlt : c < c' := by
    refine lt_of_le_of_ne hcc fun h => ?_
    subst h
    rw [sub_self, norm_zero] at hdisp
    linarith
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h
      have h1 := hcover.1
      have h2 := hcover.2
      omega
    · exact h
  have htwo : ∀ {k k' : ℕ}, c ≤ k → k ≤ k' → k' ≤ c' →
      ξ k 0 - 4 * ϱ ≤ ξ k' 0 ∧ |ξ k' 1 - ξ k 1| ≤ 4 * ϱ + κ * (ξ k' 0 - ξ k 0 + 4 * ϱ) :=
    fun {k k'} hck hkk' hk'c' =>
      PieceBandAux.two_point ξ ϱ κ hϱ hκ0 T ι hι c c' hcover hfine3 hck hkk' hk'c'
  refine ⟨?_, fun k k' hck hkk' hk'c' => (htwo hck hkk' hk'c').1, ?_⟩
  · intro k hck hkc'
    obtain ⟨a, -, haT, ha1, ha2⟩ := PieceBandAux.exists_interval ι 0 T k hT (by omega) (by omega)
    have hA := hfine a haT (by omega) (by omega)
    obtain ⟨t0, t1⟩ := PieceBandAux.coord_le (hA.1 (ι a) k le_rfl (hι a haT).le ha1 ha2)
    have hdecomp : (ξ k 1 + s * ξ k 0) - Y = ((ξ (ι a) 1 + s * ξ (ι a) 0) - Y) + (ξ k 1 - ξ (ι a)
      1) +
        s * (ξ k 0 - ξ (ι a) 0) := by ring
    have hs0 : |s * (ξ k 0 - ξ (ι a) 0)| ≤ s * (2 * ϱ) := by
      rw [abs_mul, abs_of_pos hs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left t0 hs.le
    have h1 : |ξ k 1 - ξ (ι a) 1| ≤ 2 * ϱ := by rw [abs_sub_comm]; exact t1
    rw [hdecomp]
    calc |((ξ (ι a) 1 + s * ξ (ι a) 0) - Y) + (ξ k 1 - ξ (ι a) 1) + s * (ξ k 0 - ξ (ι a) 0)|
        ≤ |(ξ (ι a) 1 + s * ξ (ι a) 0) - Y| + |ξ k 1 - ξ (ι a) 1| + |s * (ξ k 0 - ξ (ι a) 0)| :=
          abs_add_three _ _ _
      _ ≤ b / 4 + 2 * ϱ + s * (2 * ϱ) := add_le_add (add_le_add hA.2.2.2.1 h1) hs0
      _ = b / 4 + 2 * (1 + s) * ϱ := by ring
  · obtain ⟨h1, h2⟩ := htwo (le_refl c) hcc (le_refl c')
    by_contra hlt0
    rw [not_le] at hlt0
    have hn0 : ‖ξ c' 0 - ξ c 0‖ < Dmin := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hn1 : Dmin ≤ ‖ξ c' 1 - ξ c 1‖ := by
      by_contra h
      rw [not_le] at h
      have hnorm : ‖ξ c' - ξ c‖ < Dmin :=
        (pi_norm_lt_iff (by linarith)).2 fun i => by
          fin_cases i
          · simpa using hn0
          · simpa using h
      linarith
    rw [Real.norm_eq_abs] at hn1
    have hD0 : 0 ≤ |ξ c' 1 - ξ c 1| := abs_nonneg _
    have hκD : κ * (ξ c' 0 - ξ c 0) ≤ κ * |ξ c' 1 - ξ c 1| :=
      mul_le_mul_of_nonneg_left (by linarith) hκ0
    have hκϱ : κ * (4 * ϱ) ≤ 1 / 2 * (4 * ϱ) := mul_le_mul_of_nonneg_right hκ (by linarith)
    have hκD' : 1 / 2 * |ξ c' 1 - ξ c 1| ≤ |ξ c' 1 - ξ c 1| - κ * |ξ c' 1 - ξ c 1| := by
      nlinarith
    nlinarith

end AhlbergHoffman.Strict.Improvement
